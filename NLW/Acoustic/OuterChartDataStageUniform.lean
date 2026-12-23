module

public import NLW.Acoustic.OuterChartDataStageMember
public import NLW.Acoustic.OuterChartDataLayerInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Constants of the outgoing problem which precede the inward history

Section 4.2, (4.10) and Section 4.4, Proposition 4.6. The exact outgoing solutions which start from
the transition layer have constants which are chosen before the inward history, before its traces at
`κ = 1` and before the layer. They depend on the orders and on the bounds `B` and `c` of
`OuterChartStageBounds`. Only the bound for `ε` depends on the history and on the layer. The proof
puts a sequence of histories, restricted to smaller and smaller `ε`, into one family of charts and
applies the existence theorem for the flat equation to this family.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

universe u

variable {N Λ : ℕ} {ℓ : ℝ} {q J m : ℕ} {B : ℕ → ℝ} {c : ℝ}

namespace OuterChartStage

/-- Solutions on the charts of small scale are solutions on all charts, with a smaller bound for `ε`. -/
theorem layerMatched_of_restrict (A : OuterChartStage.{u} N Λ ℓ q B c) {t K : ℝ} (ht : 0 < t) {n : ℕ}
    (D : OuterChartLayer A.T J n) (h : OuterChartLayerMatchedInput N Λ (A.restrict t).lam (A.restrict t).mean
      (A.restrict t).j (A.restrict t).r ℓ m K (T := (A.restrict t).T) D) :
    OuterChartLayerMatchedInput N Λ A.lam A.mean A.j A.r ℓ m K D := by
  obtain ⟨C, hC, hCK, ε₁, hε₁, I, hI, h⟩ := h
  refine ⟨C, hC, hCK, min ε₁ t, lt_min hε₁ ht, outerChartExtendInput A.S A.j t I, ?_, fun i hi {ρ o} hρ hy ↦ ?_⟩
  · exact (hI.anti (min_le_left _ _)).extend_of_le (min_le_right _ _)
  · rw [outerChartExtendInput_eq I (hi.trans (min_le_right _ _))]
    exact h ⟨i, hi.trans (min_le_right _ _)⟩ (hi.trans (min_le_left _ _)) hρ hy

/-- The outgoing data of a member of the sequence belong to its charts of scale at most `e n`. -/
private theorem layerInput_of_scenes (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c}
    (hA : ∀ n, (A n).Normal n) {D : ∀ n, OuterChartLayer (A n).T J n} (U : OuterChartStageScenes A D)
    {e : ℕ → ℝ} (he : ∀ n, e n ≤ (U.scene n).e n)
    (hI : OuterChartInputBounds (fun p : Σ n, {i : (A n).P // (A n).scale i ≤ e n} ↦ (A p.1).scale p.2.1)
      fun p ↦ (U.scene p.1).input (U.index he p)) (n : ℕ) :
    OuterChartLayerInput (A n).S (A n).lam (A n).mean (A n).j (A n).r ℓ (e n)
      (outerChartExtendInput (A n).S (A n).j (e n) fun i ↦ (U.scene n).input (U.index he ⟨n, i⟩)) := by
  let ν (i : {i : {i : (A n).P // (A n).scale i ≤ e n} // (A n).scale i.1 ≤ e n}) :
      Σ n, {i : (A n).P // (A n).scale i ≤ e n} := ⟨n, i.1⟩
  refine OuterChartLayerInput.extend (r := (A n).r) ⟨hI.comp ν, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, ?_⟩
  have hdo (p : Σ n, (A n).P) := (A p.1).isOpen_disk p.2
  have hf := U.first_bounded hN hΛ hA
  have hs (p : Σ n, (A n).P) := U.cutoffs.contDiff_cut hdo p ((hf 0).1 p)
  have hb := outerChartAngleMean_bounded hs (U.cutoffs.cut_bounded hdo hf)
  refine ⟨fun i ↦ outerChartShiftMean ((U.scene n).χ i.1) ((U.scene n).f i.1),
    fun i ↦ contDiff_outerChartAngleMean (hs ⟨n, i.1⟩), fun k ↦ (hb k).imp fun _ h i ↦ h ⟨n, i.1⟩, fun i _ y hy ↦ ?_⟩
  have h₁ : (U.scene n).χ i.1 y = 1 := U.cutoffs.eq_one ⟨n, i.1⟩ y hy
  change (U.scene n).χ i.1 y * (A n).mean ((A n).j i.1) y + _ = _
  rw [h₁, one_mul]
  rfl

/-- Section 4.4, Proposition 4.6, for a sequence of histories with the same bounds of the traces,
restricted such that the bounds through order `n` hold on the charts of the member `n`, and with one
transition layer for the initial radius `R₀ = n + 2` for each member `n`. The orders satisfy `m ≥
22` and `m + 3 < q ≤ J + 2`. There is one constant for all members with large `n`. -/
theorem exists_layerMatched_of_sequence (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hm : 22 ≤ m) (hq : m + 3 < q)
    (hqJ : q ≤ J + 2) {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c} (hA : ∀ n, (A n).Normal n)
    (D : ∀ n, OuterChartLayer (A n).T J n) :
    ∃ K : ℕ, ∀ n, K ≤ n →
      OuterChartLayerMatchedInput N Λ (A n).lam (A n).mean (A n).j (A n).r ℓ m K (D n) := by
  obtain ⟨U⟩ := exists_outerChartStageScenes (ℓ := ℓ) hN hΛ A D
  obtain ⟨χ₂, hχ₂, h₀₁⟩ := exists_outerChartDiskCutoffs (r := fun p : Σ n, (A n).P ↦ (A p.1).r p.2)
    (fun p ↦ (A p.1).one_le p.2) (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨C₂, Dm, hC₂, hDm, hCb, hD₁, hD₂⟩ := U.exists_comparison hN hΛ hA hχ₂ (m + 1)
  have hΓ := density_sigma hA
  have hγ : c ≤ max c (B 0) := le_max_left _ _
  have hpos : 0 < max c (B 0) := hΓ.pos.trans_le hγ
  obtain ⟨e, he, hepos, hI⟩ := U.exists_input hN hΛ hA
  have hg := U.shift_bounds hA he
  -- The constants.
  obtain ⟨χ', κ, ⟨ε₂, hprof⟩, hex⟩ := exists_outerChartActual_exact_bounds hI hN hΛ hg m hm
  let C := max 4 (3 * κ)
  obtain ⟨Q, hQ, Rmin, hRmin, hR⟩ := hex C (le_max_left _ _) (le_max_right _ _) hpos
    (zero_le_one.trans hDm) (by positivity : 0 ≤ |max c (B 0)| + C₂ + 1)
  obtain ⟨Bp, hBp⟩ := hprof.exists_profileLE m
  obtain ⟨K, hK⟩ := exists_nat_ge (max (max C Bp) (max Q Rmin))
  have hKC : C ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKB : Bp ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKQ : Q ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKR : Rmin ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  refine ⟨K, fun n hn ↦ ⟨C, le_max_left _ _, hKC, ?_⟩⟩
  have hn' : Rmin ≤ outerChartStart n := by
    have h₂ : (K : ℝ) ≤ n := Nat.cast_le.mpr hn
    unfold outerChartStart
    linarith
  -- The member `n` of the sequence.
  obtain ⟨T₁, hT₁, ε₃, hε₃, hsol⟩ := U.exists_member hN hΛ hq hqJ hχ₂ h₀₁ hΓ hγ hC₂ hCb n
  obtain ⟨ε₁, hε₁, hc⟩ := hR (outerChartStart n) hn' T₁ hT₁
  refine ⟨min (min ε₁ ε₂) (min ε₃ (e n)), lt_min (lt_min hε₁ hprof.pos) (lt_min hε₃ (hepos n)), _,
    (layerInput_of_scenes hN hΛ hA U he hI n).anti ((min_le_right _ _).trans (min_le_right _ _)),
      fun i hi {ρ o} hρ hy ↦ ?_⟩
  have hi₁ := hi.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₂ := hi.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hi₃ := hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₄ := hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  let p₀ : Σ n, {i : (A n).P // (A n).scale i ≤ e n} := ⟨n, ⟨i, hi₄⟩⟩
  rw [outerChartExtendInput_eq _ hi₄]
  refine ⟨Q, hQ, hKQ, hsol i (hi₄.trans (he n)) hi₃ hDm (hD₁ ⟨n, i⟩) (hD₂ ⟨n, i⟩) ((hBp p₀ hi₂).mono hKB)
    (fun z hz ↦ ?_) (fun r o ha hr hd w₀ g₀ h₁ h₂ h₃ h₄ h₅ h₆ ↦
      hc p₀ hi₁ ha hr hd h₁ h₂ h₃ h₄ h₅ h₆) hρ hy⟩
  have hε := (A n).scale_mem i
  have hx := hprof.graph p₀ hi₂ z hz (outerChartUnscale ((A n).scale i)
    ((outerChartActual N Λ ((A n).scale i) ((U.scene n).input (U.index he p₀))
      ((U.scene n).shift (U.index he p₀)) χ').graphPoint ((A n).scale i) z)) rfl
  have hdom : (outerChartActual N Λ ((A n).scale i) ((U.scene n).input (U.index he p₀))
      ((U.scene n).shift (U.index he p₀)) χ').graphPoint ((A n).scale i) z ∈ outerChartPhysicalDomain := by
    have h₄ : 1 + (A n).scale i * (outerChartUnscale ((A n).scale i)
        ((outerChartActual N Λ ((A n).scale i) ((U.scene n).input (U.index he p₀))
          ((U.scene n).shift (U.index he p₀)) χ').graphPoint ((A n).scale i) z)).1 ∈ Ioo (-1 : ℝ) 1 := hx.1
    rwa [outerChartUnscale_one hε.1.ne'] at h₄
  exact (outerChartPhysical_velocity hI hN hΛ p₀ hdom).trans hx.2.2.1.symm

/-- Section 4.4, Proposition 4.6, with a constant `K` which depends on `N`, `Λ`, `ℓ`, on the bounds
`B` and `c` and on the orders `m ≥ 22`, `m + 3 < q ≤ J + 2`. For every inward history with these
bounds, every `R₀ = n + 2` with `n ≥ K` and every transition layer for `R₀` with residual of order
`J`, there are exact outgoing solutions from the layer with constants at most `K`, for `ε` below a
number which depends on the history and on the layer. The outgoing potentials of these solutions are
those of one family of outgoing data, in the sense of `OuterChartLayerMatchedInput`.
-/
theorem exists_layerMatchedInput (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (ℓ : ℝ) (hm : 22 ≤ m) (hq : m + 3 < q)
    (hqJ : q ≤ J + 2) (B : ℕ → ℝ) (c : ℝ) : ∃ K : ℕ, ∀ n, K ≤ n →
      ∀ (A : OuterChartStage.{u} N Λ ℓ q B c) (D : OuterChartLayer A.T J n),
        OuterChartLayerMatchedInput N Λ A.lam A.mean A.j A.r ℓ m K D := by
  by_cases hne : Nonempty (OuterChartStage.{u} N Λ ℓ q B c)
  swap
  · exact ⟨0, fun _ _ A ↦ (hne ⟨A⟩).elim⟩
  obtain ⟨A₀⟩ := hne
  obtain ⟨K, hK⟩ := exists_outerChart_uniform_of_sequences
    (D := fun n ↦ Σ A : OuterChartStage.{u} N Λ ℓ q B c, OuterChartLayer A.T J n)
    (Φ := fun K n d ↦ OuterChartLayerMatchedInput N Λ d.1.lam d.1.mean d.1.j d.1.r ℓ m (K : ℝ) d.2)
    (fun n ↦ ⟨⟨A₀, (exists_outerChartLayer A₀.T J n one_pos le_rfl).choose⟩⟩)
    (fun hB hD ↦ hD.mono (Nat.cast_le.mpr hB)) fun d ↦ by
      obtain ⟨e, he, hA⟩ := exists_normal fun n ↦ (d n).1
      obtain ⟨K, hK⟩ := exists_layerMatched_of_sequence hN hΛ hm hq hqJ hA fun n ↦ (d n).2
      exact ⟨K, fun n hn ↦ (d n).1.layerMatched_of_restrict (he n) (d n).2 (hK n hn)⟩
  exact ⟨K, fun n hn A D ↦ hK n hn ⟨A, D⟩⟩

/-- The statement `exists_layerMatchedInput` without the outgoing data. -/
theorem exists_layerMatched (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (ℓ : ℝ) (hm : 22 ≤ m) (hq : m + 3 < q)
    (hqJ : q ≤ J + 2) (B : ℕ → ℝ) (c : ℝ) : ∃ K : ℕ, ∀ n, K ≤ n →
      ∀ (A : OuterChartStage.{u} N Λ ℓ q B c) (D : OuterChartLayer A.T J n),
        OuterChartLayerMatched N Λ A.lam A.j A.r ℓ m K D :=
  (exists_layerMatchedInput hN hΛ ℓ hm hq hqJ B c).imp fun _ h n hn A D ↦ (h n hn A D).matched

end OuterChartStage

end NLW
