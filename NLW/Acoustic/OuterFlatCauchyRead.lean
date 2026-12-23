module

public import NLW.Acoustic.OuterChartBootExists
public import NLW.Acoustic.OuterChartBootSmall
public import NLW.Acoustic.OuterFlatCauchyExtend
public import NLW.Acoustic.OuterFlatCauchyFlux

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bootstrap bounds as bounds of the data at a restart

Lemma B.4(iii), shrinking domains: at each time the bounds of Proposition 4.6 control the
derivatives of the solution, read on the flat torus, over the disk of that time. The bounds are
those of (4.23) at this time.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The open disk of (4.22) at time `t`. -/
@[expose] def slowDisk (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {y | bootRadius o y < ChartSystem.chartRadius C ε R₀ r t}

variable {O : OuterProfile} {F : OuterFrame} {ε C R₀ r Q t : ℝ} {o : ℝ × ℝ} {J j : ℕ}
  {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}

/-- Spatial words of the jets of a function are its spatial derivatives, at all
real angles. -/
theorem spatial_word_eq {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f)
    (v : List BootLetter) (t : ℝ) (Y : InwardTraceParameters) :
    outerChartJet ε f ((v.map some : List (Option BootLetter)) : Multiset ChartMixed) t
      (outerChartCover Y) = outerChartWord (outerChartLetter ε) (v.map some) f (t, Y) := by
  have hperm : ((v.map some : List (Option BootLetter)) : Multiset ChartMixed).toList.Perm
      (v.map some) := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  unfold outerChartJet
  rw [outerChartWord_perm hf hperm]
  exact outerChartField_cover (hp.word (outerChartLetter ε) (v.map some)) t Y

theorem spatial_word_count (v : List BootLetter) :
    Multiset.card ((v.map some : List (Option BootLetter)) : Multiset ChartMixed) = v.length ∧
      chartRadial ((v.map some : List (Option BootLetter)) : Multiset ChartMixed) = 0 := by
  refine ⟨by simp, ?_⟩
  unfold chartRadial
  rw [Multiset.count_eq_zero]
  simp

theorem cover_mem_slab {Y : InwardTraceParameters} (hY : Y.1 ∈ slowDisk C ε R₀ r o t) :
    outerChartCover Y ∈ bootSlabDisk C ε R₀ r o t := by
  rw [bootSlabDisk_eq]
  exact mem_chartDisk.mpr hY

/-- The spatial derivatives of the solution at all real angles. -/
theorem IsOutControl_word (hw : ContDiff ℝ ∞ w) (hwp : OuterChartPeriodic w)
    (hp : ∀ v, ContDiff ℝ ∞ (p v)) (hpp : ∀ v, OuterChartPeriodic (p v))
    (h : (O.jetSystem F ε J w p).IsOutControl Q ε C R₀ r o j t) {Y : InwardTraceParameters}
    (hY : Y.1 ∈ slowDisk C ε R₀ r o t) {v : List BootLetter} (hv : v.length + 4 ≤ j) :
    |outerChartWord (outerChartLetter ε) (v.map some) w (t, Y)| ≤
        Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ t) ∧
      ∀ i, |outerChartWord (outerChartLetter ε) (v.map some) (p i) (t, Y)| ≤
        Q * (ε ^ 2 * √t * outgoingBootstrapCap j ε R₀ t) := by
  obtain ⟨hc, hr⟩ := spatial_word_count v
  obtain ⟨h₁, h₂⟩ := (h.2 _ (cover_mem_slab hY)).2.1 _ (by rw [hc]; exact hv) hr
  constructor
  · rw [← spatial_word_eq hw hwp]
    exact h₁
  · intro i
    rw [← spatial_word_eq (hp i) (hpp i)]
    exact h₂ i

/-- The size of the velocity difference and the time coefficient at all real
angles. -/
theorem IsOutControl_small (hwp : OuterChartPeriodic w) (hOp : O.Periodic) (hQ : 0 ≤ Q) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 1 ≤ R₀)
    (ht : ε ^ 2 * R₀ ≤ t) (ht' : t ≤ 3 / 2) (hj : 4 ≤ j)
    (hsmall : 2 * Q * ChartSystem.capConstant j * ε ≤ 1 / 4)
    (h : (O.jetSystem F ε J w p).IsOutControl Q ε C R₀ r o j t) {Y : InwardTraceParameters}
    (hY : Y.1 ∈ slowDisk C ε R₀ r o t) :
    |w (t, Y)| ≤ 1 / 4 ∧ 1 / 2 * t ≤ (O.system F ε w p).A (t, Y) := by
  have hx := cover_mem_slab hY
  have h₁ := (h.abs_le hQ hε hε₁ hR ht ht' hx (z := 0) (by simpa using hj)).1
  have e₁ : (O.jetSystem F ε J w p).w 0 t (outerChartCover Y) = w (t, Y) := by
    change outerChartJet ε w 0 t (outerChartCover Y) = _
    rw [outerChartJet_nil]
    exact outerChartField_cover hwp t Y
  rw [e₁] at h₁
  refine ⟨h₁.trans hsmall, ?_⟩
  have h₂ := (h.2 _ hx).1
  have hap : OuterChartPeriodic (O.a₁ F ε) := hOp.a₁
  have hqp : OuterChartPeriodic fun z ↦ w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹) :=
    hwp.map₂ (hOp.speed (F := F) (ε := ε)) fun a b ↦ a * (b⁻¹ * (b + a)⁻¹)
  have e₂ : (O.jetSystem F ε J w p).A ε 0 t (outerChartCover Y) = (O.system F ε w p).A (t, Y) := by
    rw [ChartSystem.A_nil]
    change t + ε ^ 2 * outerChartJet ε (O.a₁ F ε) 0 t (outerChartCover Y) -
      outerChartJet ε (fun z ↦ w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹)) 0 t
        (outerChartCover Y) = _
    rw [outerChartJet_nil, outerChartJet_nil]
    have k₁ : O.a₁ F ε (t, outerChartSection (outerChartCover Y)) = O.a₁ F ε (t, Y) :=
      outerChartField_cover hap t Y
    have k₂ : (fun z ↦ w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹))
        (t, outerChartSection (outerChartCover Y)) =
          w (t, Y) * ((O.speed F ε (t, Y))⁻¹ * (O.speed F ε (t, Y) + w (t, Y))⁻¹) :=
      outerChartField_cover hqp t Y
    rw [k₁]
    change _ - (fun z ↦ w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹))
      (t, outerChartSection (outerChartCover Y)) = _
    rw [k₂]
    rfl
  rw [e₂] at h₂
  have := (abs_le.mp h₂).1
  linarith only [this]

/-- The derivatives of a function read on the flat torus. -/
theorem flatWord_pull_word {L : ℝ} {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : OuterChartPeriodic f) (t : ℝ) (v : List BootLetter) :
    EqOn (flatWord v (flatPull o L f t)) (fun x ↦ (v.map (flatScale L)).prod *
      outerChartWord (outerChartLetter ε) (v.map some) f (t, flatChart o L x)) flatInner := by
  induction v with
  | nil =>
    intro x _
    simp [flatPull]
  | cons l v ih =>
    intro x hx
    have hsm := contDiff_outerChartWord (δ := outerChartLetter ε) hf (v.map some)
    have hper := hp.word (δ := outerChartLetter ε) (v.map some)
    have h₁ := outerChartWord_congr_of_isOpen (δ := flatDir) isOpen_flatInner ih [l] hx
    rw [flatWord_cons]
    refine h₁.trans ?_
    have h₂ := congrFun (flatWord_const_mul (v.map (flatScale L)).prod
      (isFlat_pull (o := o) (L := L) hsm hper t) [l]) x
    refine h₂.trans ?_
    rw [flatWord_pull hsm hper t l hx, List.map_cons, List.map_cons, List.prod_cons,
      outerChartWord_cons]
    change _ * (_ * inwardTraceDirectional (outerChartLetter ε (some l)) _ _) = _
    ring

theorem abs_scale_prod_le {L : ℝ} (hL : 1 ≤ L) (v : List BootLetter) :
    |(v.map (flatScale L)).prod| ≤ L ^ v.length := by
  induction v with
  | nil => simp
  | cons l v ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ, mul_comm]
    refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg (zero_le_one.trans hL) _)
    rcases l with i | i
    · change |(1 : ℝ)| ≤ L
      rwa [abs_one]
    · change |L| ≤ L
      rw [abs_of_nonneg (zero_le_one.trans hL)]

end NLW
