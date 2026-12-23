module

public import NLW.Acoustic.OuterChartDataFinal
public import NLW.Acoustic.OuterChartDataSeedGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing problem started from the transition layer

Sections 4.2 and 4.3. Assuming the link `OuterChartSeedLink` of the traces at `κ = 1` to the
outgoing profiles, the outgoing data, the graphs and the transition layers near all initial radii
are constructed on the large charts, with the facts used for the matching. The bootstrap bounds for
the solutions which start from the transition layer are in `OuterChartDataLayerExact`. The function
`B₁` is that of Lemma 3.10.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- The disks of radius `a r` in the charts of radius `r`. -/
@[expose] def outerChartInner (a : ℝ) (r : P → ℝ) (i : P) : Set (ℝ × ℝ) := outerChartDisk (a * r i)

/-- The data of the outgoing problem on a family of large charts of the layer
construction: the transition layers, the cutoffs, the function of the first trace,
the thresholds for `ε` and the graphs. -/
structure OuterChartScene (N Λ : ℕ) (T : SeedTaperTraces S) (lam mean heat : K → ℝ × ℝ → ℝ)
    (rest : K → InwardTraceParameters → ℝ) (j : P → K) (r : P → ℝ) (ℓ : ℝ) where
  X : OuterChartTransition K
  χ : P → ℝ × ℝ → ℝ
  f : P → InwardTraceParameters → ℝ
  e : ℕ → ℝ
  σ : OuterChartIndexed e (fun i ↦ outerChartScale S (j i)) → ℝ → ℝ
  e_pos : ∀ n, 0 < e n
  e_le : ∀ n, e n ≤ X.threshold n
  cutoffs : OuterChartCutoffs (outerChartInner (3 / 4) r) (fun i ↦ S.disk (j i)) χ
  clamp : ∀ p, OuterChartClamp (outerChartScale S (j p.1.2) ^ 2) (σ p)

namespace OuterChartScene

variable {j : P → K} {r : P → ℝ} {ℓ : ℝ}
  (Z : OuterChartScene N Λ T lam mean heat rest j r ℓ)

/-- The outgoing data of the scene. -/
@[expose] noncomputable def input :
    OuterChartIndexed Z.e (fun i ↦ outerChartScale S (j i)) → OuterChartInput :=
  outerChartFull N Λ (fun i ↦ outerChartScale S (j i)) (fun i ↦ lam (j i))
    (outerChartInner (3 / 4) r) Z.χ (fun i ↦ heat (j i))
      ((outerChartSeedEntry T mean rest).reindex j) Z.f ℓ (Z.X.reindex j) Z.e

/-- The graphs of the scene: the constant `c₀` and the correction `B₁` of the layer construction. -/
@[expose] noncomputable def shift
    (p : OuterChartIndexed Z.e (fun i ↦ outerChartScale S (j i))) : OuterChartShift :=
  outerChartSeedShift T (Z.χ p.1.2) (Z.σ p) (j p.1.2)

/-- The graphs of the scene for `ε² ≤ s ≤ 13 / 8` and slow positions in the disk of radius `3 r /
4`: the height is the clock primitive of the leading outgoing velocity plus `c₀ + ε B₁`. -/
theorem rise_eq (p : OuterChartIndexed Z.e (fun i ↦ outerChartScale S (j i))) {q : OuterChartPoint}
    (hq₁ : q.1 ∈ Icc (outerChartScale S (j p.1.2) ^ 2) (13 / 8))
    (hq₂ : q.2.1 ∈ outerChartInner (3 / 4) r p.1.2) :
    outerChartRise N Λ (outerChartScale S (j p.1.2)) (Z.input p) (Z.shift p) q =
      (outerPrimitive (10 * N) (outerChartScale S (j p.1.2))
        (outerChartFlatSource N Λ (lam (j p.1.2)) (outerChartScale S (j p.1.2))) q + T.shift) +
          outerChartScale S (j p.1.2) * outerChartSeedCorrection T (j p.1.2) q.2 := by
  have hε := outerChartScale_mem S (j p.1.2)
  have h₁ : outerChartShape N Λ (outerChartScale S (j p.1.2)) (Z.input p) (Z.shift p).σ q =
      outerPrimitive (10 * N) (outerChartScale S (j p.1.2))
        (outerChartFlatSource N Λ (lam (j p.1.2)) (outerChartScale S (j p.1.2))) q := by
    refine outerChart_outerPrimitive_congr hε.1.ne' fun θ ↦ ?_
    unfold outerChartSource outerChartRadius outerChartFlatSource
    have h₂ : (Z.shift p).σ q.1 = q.1 := (Z.clamp p).eq _ hq₁
    dsimp only
    rw [h₂]
    rfl
  have h₂ : (Z.shift p).H q = outerChartSeedCorrection T (j p.1.2) q.2 :=
    Z.cutoffs.cut_eq p.1.2 _ hq₂
  unfold outerChartRise
  rw [h₁, h₂]
  rfl

end OuterChartScene

/-- The layers of a transition are given, near each initial radius `R₀ = n + 2`, by a transition layer
with residual of order `J`. -/
@[expose] def OuterChartFromLayer (T : SeedTaperTraces S) (J : ℕ) (X : OuterChartTransition K) :
    Prop :=
  ∀ n, ∃ D : OuterChartLayer T J n, OuterChartHasLayer D X

/-- The facts about a scene with the transition layers `D n` which are used for the matching: the bounds of the
transition, the arrival data, the input bounds, the graph bounds and the agreement of the graphs. -/
structure OuterChartScene.Facts {j : P → K} {r : P → ℝ} {ℓ : ℝ}
    (Z : OuterChartScene N Λ T lam mean heat rest j r ℓ) {J : ℕ} (D : ∀ n, OuterChartLayer T J n) :
    Prop where
  layer : ∀ n, OuterChartHasLayer (D n) Z.X
  transition :
    OuterChartTransitionBounds (outerChartScale S) S.disk (outerChartSeedShape T) T.shift Z.X
  arrival : OuterChartArrival N Λ (fun i ↦ outerChartScale S (j i)) (fun i ↦ lam (j i))
    (outerChartInner (3 / 4) r) (fun i ↦ S.disk (j i)) Z.χ (fun i ↦ heat (j i))
      ((outerChartSeedEntry T mean rest).reindex j) Z.f
  input : OuterChartInputBounds (fun p ↦ outerChartScale S (j p.1.2)) Z.input
  shift : OuterChartShiftBounds N Λ (fun p ↦ outerChartScale S (j p.1.2))
    (fun p ↦ outerChartScale S (j p.1.2) ^ 2) Z.input Z.shift
  agree : OuterChartGraphsAgree N Λ (fun i ↦ outerChartScale S (j i)) (outerChartInner (3 / 4) r)
    (Z.X.reindex j) Z.e Z.input Z.shift

namespace OuterChartSeedLink

variable (h : OuterChartSeedLink T N Λ lam mean heat rest) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  {j : P → K} {r : P → ℝ} (hr : ∀ i, 1 ≤ r i) (hdisk : ∀ i, S.disk (j i) = outerChartDisk (r i))
include h hN hΛ hr hdisk

omit h hN hΛ in
private theorem inner_subset {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (i : P) :
    outerChartInner a r i ⊆ S.disk (j i) := by
  have h₀ : 0 ≤ r i := zero_le_one.trans (hr i)
  rw [hdisk]
  exact outerChartDisk_subset (mul_nonneg ha h₀) (mul_le_of_le_one_left h₀ ha₁)

/-- For given transition layers `D n` and given cutoffs `χ` there is a scene with these layers and cutoffs and
with the facts used for the matching. All bounds are uniform over the charts, and those for the
outgoing data and the graphs also in the initial radius. -/
theorem exists_scene_of_cutoffs (ℓ : ℝ) {J : ℕ} (D : ∀ n, OuterChartLayer T J n)
    {χ : P → ℝ × ℝ → ℝ}
    (hc : OuterChartCutoffs (outerChartInner (3 / 4) r) (fun i ↦ S.disk (j i)) χ) :
    ∃ Z : OuterChartScene N Λ T lam mean heat rest j r ℓ, Z.χ = χ ∧ Z.Facts D := by
  obtain ⟨X, hX, hdesc⟩ := h.exists_transition D
  have hE := (h.entry_bounds hN hΛ).reindex j
  obtain ⟨f, hf, hft, hfe⟩ := hE.exists_first hN hΛ
  have H : OuterChartArrival N Λ (fun i ↦ outerChartScale S (j i)) (fun i ↦ lam (j i))
      (outerChartInner (3 / 4) r) (fun i ↦ S.disk (j i)) χ (fun i ↦ heat (j i))
        ((outerChartSeedEntry T mean rest).reindex j) f :=
    { entry := hE
      isOpen := fun i ↦ isOpen_outerChartDisk _
      subset := inner_subset hr hdisk (by norm_num) (by norm_num)
      cutoffs := hc
      heat := h.heat_trace.reindex j
      first := hf
      first_turn := hft
      first_eq := hfe }
  obtain ⟨e, he, hI⟩ := H.exists_uniform hN hΛ (hX.reindex j) ℓ
  choose σ hσ using fun p : OuterChartIndexed e (fun i ↦ outerChartScale S (j i)) ↦
    exists_isOuterChartClamp (pow_pos (outerChartScale_mem S (j p.1.2)).1 2)
      (pow_le_one₀ (outerChartScale_mem S (j p.1.2)).1.le (outerChartScale_mem S (j p.1.2)).2)
  let Z : OuterChartScene N Λ T lam mean heat rest j r ℓ :=
    { X := X
      χ := χ
      f := f
      e := e
      σ := σ
      e_pos := fun n ↦ (he n).1
      e_le := fun n ↦ (he n).2
      cutoffs := hc
      clamp := hσ }
  have hg := h.shift_bounds (fun p : OuterChartIndexed e (fun i ↦ outerChartScale S (j i)) ↦
    j p.1.2) (hc.reindex fun p : OuterChartIndexed e (fun i ↦ outerChartScale S (j i)) ↦
      p.1.2) (I := Z.input) (fun _ ↦ rfl) hσ
  refine ⟨Z, rfl, hdesc, hX, H, hI, hg, fun p q hq ↦ ?_⟩
  let ε₀ := (D p.1.1).ε₀
  have hs := (D p.1.1).small
  obtain ⟨hle, hgr, -, -⟩ := hdesc p.1.1
  have hend := (D p.1.1).le_hi
  have hε := outerChartScale_mem S (j p.1.2)
  have hk : S.eps (S.base (j p.1.2)) ≤ ε₀ := (p.2.trans (he p.1.1).2).trans hle
  have hstart : 2 ≤ outerChartStart p.1.1 := by
    unfold outerChartStart
    linarith [Nat.cast_nonneg (α := ℝ) p.1.1]
  have hq' : q ∈ outerChartBand (outerChartStart p.1.1) (S.disk (j p.1.2)) :=
    ⟨hq.1, H.subset p.1.2 hq.2⟩
  have h₁ := h.seed_graph hs hk hstart (by linarith) hq'
  have h₂ : outerChartRise N Λ (outerChartScale S (j p.1.2)) (Z.input p) (Z.shift p)
      (outerChartScale S (j p.1.2) ^ 2 * q.1, q.2) =
      (outerPrimitive (10 * N) (outerChartScale S (j p.1.2))
        (outerChartFlatSource N Λ (lam (j p.1.2)) (outerChartScale S (j p.1.2)))
          (outerChartScale S (j p.1.2) ^ 2 * q.1, q.2) + T.shift) +
        outerChartScale S (j p.1.2) * outerChartSeedCorrection T (j p.1.2) q.2 := by
    have hd := outerChartBand_mem_layer (k := ⟨j p.1.2, hk⟩) (hM := (D p.1.1).M_pos)
      (hhi := (D p.1.1).hi_pos) (hε₀ := (D p.1.1).lt_one) hstart (by linarith) hq'
    have h₃ : |-(outerChartScale S (j p.1.2) * q.1)| ≤ 1 := hs.outArg_le ⟨j p.1.2, hk⟩ _ hd
    rw [abs_neg] at h₃
    have h₄ := (abs_le.mp h₃).2
    have h₅ : 1 < q.1 := by linarith [hq.1.1]
    refine Z.rise_eq p ⟨le_mul_of_one_le_right (pow_pos hε.1 2).le h₅.le, ?_⟩ hq.2
    have h₇ : outerChartScale S (j p.1.2) ^ 2 * q.1 =
        outerChartScale S (j p.1.2) * (outerChartScale S (j p.1.2) * q.1) := by ring
    dsimp only
    rw [h₇]
    nlinarith [hε.1, hε.2, mul_pos hε.1 (zero_lt_one.trans h₅)]
  change X.graph p.1.1 (j p.1.2) q = _
  rw [hgr, h₁, h₂]
  ring

/-- There are transition layers from the layer construction, with residual of any order `J`, and a scene
with these layers and the facts of `OuterChartScene.Facts`. -/
theorem exists_scene (ℓ : ℝ) (J : ℕ) :
    ∃ Z : OuterChartScene N Λ T lam mean heat rest j r ℓ, OuterChartFromLayer T J Z.X ∧
      OuterChartTransitionBounds (outerChartScale S) S.disk (outerChartSeedShape T) T.shift Z.X ∧
      OuterChartArrival N Λ (fun i ↦ outerChartScale S (j i)) (fun i ↦ lam (j i))
        (outerChartInner (3 / 4) r) (fun i ↦ S.disk (j i)) Z.χ (fun i ↦ heat (j i))
          ((outerChartSeedEntry T mean rest).reindex j) Z.f ∧
      OuterChartInputBounds (fun p ↦ outerChartScale S (j p.1.2)) Z.input ∧
      OuterChartShiftBounds N Λ (fun p ↦ outerChartScale S (j p.1.2))
        (fun p ↦ outerChartScale S (j p.1.2) ^ 2) Z.input Z.shift ∧
      OuterChartGraphsAgree N Λ (fun i ↦ outerChartScale S (j i)) (outerChartInner (3 / 4) r)
        (Z.X.reindex j) Z.e Z.input Z.shift := by
  choose D _ using fun n ↦ exists_outerChartLayer T J n one_pos (le_refl (outerChartStart n + 2))
  obtain ⟨χ, hχ, -⟩ := exists_outerChartDiskCutoffs hr (a := 3 / 4) (b := 1) (by norm_num)
    (by norm_num)
  have hc : OuterChartCutoffs (outerChartInner (3 / 4) r) (fun i ↦ S.disk (j i)) χ := by
    have h₁ : (fun i ↦ S.disk (j i)) = fun i ↦ outerChartDisk (1 * r i) :=
      funext fun i ↦ by rw [one_mul, hdisk]
    rw [h₁]
    exact hχ
  obtain ⟨Z, -, hZ⟩ := h.exists_scene_of_cutoffs hN hΛ hr hdisk ℓ D hc
  exact ⟨Z, fun n ↦ ⟨D n, hZ.layer n⟩, hZ.transition, hZ.arrival, hZ.input, hZ.shift, hZ.agree⟩

end OuterChartSeedLink

end NLW
