module

public import NLW.Acoustic.OuterChartDataSeedLayer
public import NLW.Acoustic.OuterChartDataCollar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition layers with their bounds near all initial radii

Section 4.2, (4.13), and Section 4.3. The layer expansion gives the velocity `R^in
- ε² (u₀ + ε u₀ w)` and the potential `G^in + ε⁴ u₀ H` on the moving graphs, where `u₀` is the
function `R̂₀` of (4.11). Near each initial radius these have the bounds which are used for the
matching with the outgoing data.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- The outgoing primitive at `κ = 1` as a function of the slow position and the angles. -/
@[expose] def outerChartSeedShape (T : SeedTaperTraces S) (k : K)
    (z : InwardTraceParameters) : ℝ := T.outgoing k ((0, z.1), z.2)

/-- The coefficient `Γ` as a function of the slow position. -/
@[expose] def outerChartSeedDensity (T : SeedTaperTraces S) (k : K) (y : ℝ × ℝ) : ℝ :=
  T.gap k ((0, y), 0)

private theorem two_le_start (n : ℕ) : 2 ≤ outerChartStart n := by
  unfold outerChartStart
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem outerChartSeedShape_bounded (T : SeedTaperTraces S) :
    OuterChartSlabBounded S.disk (outerChartSeedShape T) :=
  T.outgoing_good.1.outerChart_slice (r := 0) (by rw [T.hi_eq]; norm_num) (lo' := -2)
    (fun k ↦ (T.lo_eq k).le) (by norm_num)

/-- The coefficient `Γ` satisfies the bounds for a density over the charts. -/
theorem exists_outerChartSeedDensity (T : SeedTaperTraces S) : ∃ γ₀ Γmax : ℝ, γ₀ ≤ Γmax ∧
    OuterChartDensity S.disk (outerChartSeedDensity T) γ₀ Γmax := by
  obtain ⟨a, ha, hlow⟩ := T.gap_prop.exists_lower
  obtain ⟨b, hb, hup⟩ := T.gap_prop.exists_upper
  have hm (k : K) (y : ℝ × ℝ) (hy : y ∈ S.disk k) : (((0, y), 0) : Lift) ∈ S.dom k := by
    refine ⟨⟨?_, hy⟩, mem_univ _⟩
    change (0 : ℝ) ∈ Ioo (S.lo k) S.hi
    rw [T.lo_eq, T.hi_eq]
    exact ⟨by norm_num, by norm_num⟩
  refine ⟨min a b, b, min_le_right _ _, lt_min ha hb, fun n ↦ ?_, fun k y hy ↦
    ⟨(min_le_left _ _).trans (hlow k _ (hm k y hy)), hup k _ (hm k y hy)⟩⟩
  have h₁ := (T.gap_prop.cls.outerChart_slice (r := 0) (by rw [T.hi_eq]; norm_num) (lo' := -2)
    (fun k ↦ (T.lo_eq k).le) (by norm_num)) n
  exact h₁.comp_slope (OuterChartJetSlope.linear (fun _ : K ↦
    ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) fun _ ↦ le_rfl)
      (fun k ↦ isOpen_outerChartSlab (S.disk_open k)) (fun _ ↦ subset_rfl) S.disk_open
        (fun _ ↦ subset_rfl) (fun _ _ hy ↦ hy) fun _ _ hy ↦ hy

/-- The leading velocity `u₀` of the layer is the logarithmic root for `Γ`. -/
theorem outerChartSeed_root_eq {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
    (h : T.Small M hi ε₀ hM hhi hε₀) {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift}
    (hq : q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k) :
    h.coeff.root k q = layerRoot (outerChartSeedDensity T k.1 q.1.2) q.1.1 := by
  have h₁ := SeedTaperTraces.trace_mem_dom T hq
  have h₂ : T.gap k.1 ((0, q.1.2), q.2) = T.gap k.1 ((0, q.1.2), 0) :=
    T.gap_prop.indep k.1 _ h₁ _ ⟨h₁.1, mem_univ _⟩ rfl
  change layerRoot (T.gap k.1 ((0, q.1.2), q.2)) q.1.1 = _
  rw [h₂]
  rfl

/-- A transition layer for the initial radius `R₀ = n + 2` over the traces `T`: the length `M > 0` and
the right end `hi ≥ R₀ + 2` of the logarithmic interval, a bound `ε₀ < 1` for `ε` for which the graphs
satisfy `Small`, and a relative velocity `w` of the class of the layer for which the residual of the
layer equation is `ε^J` times a function of the class. -/
structure OuterChartLayer (T : SeedTaperTraces S) (J n : ℕ) where
  M : ℝ
  hi : ℝ
  ε₀ : ℝ
  M_pos : 0 < M
  hi_pos : 0 < hi
  lt_one : ε₀ < 1
  pos : 0 < ε₀
  le_hi : outerChartStart n + 2 ≤ hi
  small : T.Small M hi ε₀ M_pos hi_pos lt_one
  w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ
  good : (S.layer M hi ε₀ M_pos hi_pos lt_one).Good w
  residual : ∃ G, (S.layer M hi ε₀ M_pos hi_pos lt_one).Good G ∧
    ∀ k, ∀ q ∈ (S.layer M hi ε₀ M_pos hi_pos lt_one).dom k,
      small.coeff.res w k q = S.eps (S.base k.1) ^ J * G k q

/-- For all lengths `M > 0` and right ends `hi ≥ R₀ + 2` there is a transition layer with residual of any
order. -/
theorem exists_outerChartLayer (T : SeedTaperTraces S) (J n : ℕ) {M hi : ℝ} (hM : 0 < M)
    (hhi : outerChartStart n + 2 ≤ hi) : ∃ D : OuterChartLayer T J n, D.M = M ∧ D.hi = hi := by
  have hhi₀ : 0 < hi := by linarith [two_le_start n]
  obtain ⟨ε₀, hε₀, hpos, hs⟩ := T.exists_small M hi hM hhi₀
  obtain ⟨w, A, B, hw, hA, hB, -, hres⟩ := SeedTaperCoeff.exists_res_eq hs.coeff J
  exact ⟨⟨M, hi, ε₀, hM, hhi₀, hε₀, hpos, hhi, hs, w, hw, _,
    hA.add ((SeedTaperAtlas.Good.eps _).mul hB), hres⟩, rfl, rfl⟩

/-- The transition `X` is given near the initial radius `R₀ = n + 2` by the layer `D`: by its moving
graphs and its relative velocity. -/
@[expose] def OuterChartHasLayer {J n : ℕ} (D : OuterChartLayer T J n) (X : OuterChartTransition K) :
    Prop :=
  X.threshold n ≤ D.ε₀ ∧ X.graph n = outerChartSeedAt S D.ε₀ (T.rise D.ε₀) ∧
    X.layer n = outerChartSeedAt S D.ε₀ (fun k q ↦ D.small.coeff.root k q * D.w k q) ∧
    X.pot n = outerChartSeedAt S D.ε₀ (fun k q ↦ D.small.coeff.root k q * D.small.coeff.pot D.w k q)

/-- Section 4.2, (4.13), near all initial radii. For a transition layer `D n` for each initial
radius `R₀ = n + 2` there is a transition given by these layers with the bounds of
`OuterChartTransitionBounds`. -/
theorem OuterChartSeedLink.exists_transition (h : OuterChartSeedLink T N Λ lam mean heat rest)
    {J : ℕ} (D : ∀ n, OuterChartLayer T J n) : ∃ X : OuterChartTransition K,
      OuterChartTransitionBounds (outerChartScale S) S.disk (outerChartSeedShape T) T.shift X ∧
      ∀ n, OuterChartHasLayer (D n) X := by
  let ε₀ : ℕ → ℝ := fun n ↦ (D n).ε₀
  have hε₀ (n : ℕ) : ε₀ n < 1 := (D n).lt_one
  have hpos (n : ℕ) : 0 < ε₀ n := (D n).pos
  have hs (n : ℕ) := (D n).small
  let w := fun n ↦ (D n).w
  have hw (n : ℕ) := (D n).good
  obtain ⟨X₀, hX₀, hXb⟩ := T.exists_profile_bound
  let size : ℕ → ℝ := fun n ↦ outerChartStart n + 2 + 2 * X₀ + |T.shift|
  let t : ℕ → ℝ := fun n ↦ min (ε₀ n) (min (X₀ + 1)⁻¹ (2 / size n))
  have hsize (n : ℕ) : 0 < size n := by
    have := two_le_start n
    have := abs_nonneg T.shift
    change 0 < outerChartStart n + 2 + 2 * X₀ + |T.shift|
    linarith
  have ht₀ (n : ℕ) : t n ≤ ε₀ n := min_le_left _ _
  have hend (n : ℕ) : outerChartStart n + 1 ≤ (D n).hi := by linarith [(D n).le_hi]
  let X : OuterChartTransition K :=
    { threshold := t
      size := size
      graph := fun n ↦ outerChartSeedAt S (ε₀ n) (T.rise (ε₀ n))
      lower := fun n ↦ outerChartSeedAt S (ε₀ n) (outerChartSeedLower T (ε₀ n))
      layer := fun n ↦ outerChartSeedAt S (ε₀ n) fun k q ↦ (hs n).coeff.root k q * w n k q
      pot := fun n ↦ outerChartSeedAt S (ε₀ n) fun k q ↦
        (hs n).coeff.root k q * (hs n).coeff.pot (w n) k q }
  have hband (n : ℕ) {F : {k // S.eps (S.base k) ≤ ε₀ n} → Lift → ℝ}
      (hF : (S.layer (D n).M (D n).hi (ε₀ n) (D n).M_pos (D n).hi_pos (hε₀ n)).Good F) := hF.outerChart_band (two_le_start n) (hend n) (ht₀ n)
  have hgraph (n : ℕ) (k : {k // outerChartScale S k ≤ t n}) {q : OuterChartPoint}
      (hq : q ∈ outerChartBand (outerChartStart n) (S.disk k.1)) :
      X.graph n k.1 q = -q.1 + outerChartSeedShape T k.1 q.2 + T.shift +
        outerChartScale S k.1 * X.lower n k.1 q := by
    have hk : S.eps (S.base k.1) ≤ ε₀ n := k.2.trans (ht₀ n)
    have hd := outerChartBand_mem_layer (k := ⟨k.1, hk⟩) (hM := (D n).M_pos)
      (hhi := (D n).hi_pos) (hε₀ := hε₀ n) (two_le_start n) (hend n) hq
    change outerChartSeedAt S (ε₀ n) _ k.1 q = _ + outerChartScale S k.1 *
      outerChartSeedAt S (ε₀ n) _ k.1 q
    rw [outerChartSeedAt_eq hk, outerChartSeedAt_eq hk, outerChartSeed_rise_eq (hs n) hd]
    rfl
  have hturn (n : ℕ) {F : {k // S.eps (S.base k) ≤ ε₀ n} → Lift → ℝ}
      (hF : (S.layer (D n).M (D n).hi (ε₀ n) (D n).M_pos (D n).hi_pos (hε₀ n)).Good F) (k : K) (hk : outerChartScale S k ≤ t n) {z : InwardTraceParameters}
      (hz : z ∈ outerChartSlab (S.disk k)) (j : Fin 2) :
      outerChartSeedAt S (ε₀ n) F k (outerChartStart n, z + (outerChartTurn j).2) =
        outerChartSeedAt S (ε₀ n) F k (outerChartStart n, z) := by
    have hk' : S.eps (S.base k) ≤ ε₀ n := hk.trans (ht₀ n)
    have hq : ((outerChartStart n, z) : OuterChartPoint) ∈
        outerChartBand (outerChartStart n) (S.disk k) := ⟨⟨by linarith, by linarith⟩, hz⟩
    have hd := outerChartBand_mem_layer (k := ⟨k, hk'⟩) (hM := (D n).M_pos)
      (hhi := (D n).hi_pos) (hε₀ := hε₀ n) (two_le_start n) (hend n) hq
    rw [outerChartSeedAt_eq hk', outerChartSeedAt_eq hk']
    have h₁ := hF.reg.outerChart_turn ⟨k, hk'⟩ hd j
    have h₂ : ((outerChartStart n, z) : OutgoingJetPoint) + outerChartTurn j =
        (outerChartStart n, z + (outerChartTurn j).2) := Prod.ext (add_zero _) rfl
    rw [h₂] at h₁
    exact h₁
  refine ⟨X, ⟨fun n ↦ lt_min (hpos n) (lt_min (by positivity) (div_pos two_pos (hsize n))),
    fun n k hk ↦ ?_, fun n ↦ ⟨?_, fun m ↦ (outerChartSeedShape_bounded T m).reindex Subtype.val,
      hband n (outerChartSeedLower_good (hs n)), hband n ((hs n).coeff.root_good.mul (hw n)),
        fun k q hq ↦ ?_, fun k q hq ↦ hgraph n k hq⟩,
      fun n ↦ hband n ((hs n).coeff.root_good.mul (SeedTaperCoeff.pot_good (hw n))),
      fun n k hk z hz j ↦ hturn n (hs n).rise_good k hk hz j,
      fun n k hk z hz j ↦ hturn n ((hs n).coeff.root_good.mul
        (SeedTaperCoeff.pot_good (hw n))) k hk hz j⟩,
    fun n ↦ ⟨ht₀ n, rfl, rfl, rfl⟩⟩
  · have h₁ : outerChartScale S k ≤ 2 / size n :=
      hk.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (hsize n)).mp h₁
  · have := two_le_start n
    have := abs_nonneg T.shift
    change 1 < outerChartStart n + 2 + 2 * X₀ + |T.shift|
    linarith
  · have hk : S.eps (S.base k.1) ≤ ε₀ n := k.2.trans (ht₀ n)
    have hd := outerChartBand_mem_layer (k := ⟨k.1, hk⟩) (hM := (D n).M_pos)
      (hhi := (D n).hi_pos) (hε₀ := hε₀ n) (two_le_start n) (hend n) hq
    have hout := (hs n).outArg_mem ⟨k.1, hk⟩ _ hd
    have hm₁ : seedTaperGraphMap (SeedTaperTraces.outArg S (ε₀ := ε₀ n) ⟨k.1, hk⟩)
        (outerChartLiftPoint q) ∈ S.dom k.1 := ⟨⟨hout, hq.2⟩, mem_univ _⟩
    have hm₂ := SeedTaperTraces.trace_mem_dom T hd
    have hr₀ : 0 < q.1 := by linarith [hq.1.1, two_le_start n]
    have h₁ := h.outgoing_shift_le k.1 hm₁ (by
      change -(S.eps (S.base k.1) * q.1) < 0
      exact neg_neg_of_pos (mul_pos (S.eps_pos _) hr₀)) (abs_le.mp ((hs n).outArg_le
        ⟨k.1, hk⟩ _ hd)).1
    have h₂ := (hXb k.1 _ hm₁).1
    have h₃ := (hXb k.1 _ hm₂).2.1
    have hε := outerChartScale_mem S k.1
    have h₄ : outerChartScale S k.1 * X₀ ≤ 1 := by
      have h₅ : outerChartScale S k.1 ≤ (X₀ + 1)⁻¹ :=
        k.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h₆ := mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ X₀ + 1)
      rw [inv_mul_cancel₀ (by positivity)] at h₆
      linarith [hε.1]
    have h₇ : |outerChartScale S k.1 * T.correction k.1
        ((0, (outerChartLiftPoint q).1.2), (outerChartLiftPoint q).2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε.1]
      exact (mul_le_mul_of_nonneg_left h₃ hε.1.le).trans h₄
    have h₈ : X.graph n k.1 q = -q.1 + T.outgoing k.1 (seedTaperGraphMap
        (SeedTaperTraces.outArg S (ε₀ := ε₀ n) ⟨k.1, hk⟩) (outerChartLiftPoint q)) + T.shift +
          outerChartScale S k.1 * T.correction k.1
            ((0, (outerChartLiftPoint q).1.2), (outerChartLiftPoint q).2) := by
      change outerChartSeedAt S (ε₀ n) _ k.1 q = _
      rw [outerChartSeedAt_eq hk]
      rfl
    have h₉ := abs_le.mp h₇
    have h₁₀ := abs_le.mp h₂
    have h₁₁ : outerChartStart n - 1 < q.1 := hq.1.1
    have h₁₂ : q.1 < outerChartStart n + 1 := hq.1.2
    have h₁₃ := two_le_start n
    have h₁₄ := neg_abs_le T.shift
    rw [h₈]
    refine ⟨?_, by linarith [h₉.2]⟩
    change -(outerChartStart n + 2 + 2 * X₀ + |T.shift|) < _
    linarith [h₉.1, h₁₀.1]

end NLW
