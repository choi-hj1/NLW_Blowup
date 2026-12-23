module

public import NLW.Acoustic.OuterChartDataSmallClass
public import NLW.Acoustic.SeedTaperPackets
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Change of the charts of a window

The class on a window restricts to smaller disks and to a part of the charts, and the class on two
families of charts gives the class on their union. On the slices `|x| < 2` and planar disks of
radius at least one, every point allows unit steps into the domain.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K P P₁ P₂ : Type*} {W : SeedTaperWindow K}

/-- The window over charts `j i` with new disks `Y i`. -/
@[expose] def outerChartSubWindow (W : SeedTaperWindow K) (j : P → K) (Y : P → Set (ℝ × ℝ))
    (hY : ∀ i, IsOpen (Y i)) (hc : ∀ i, Convex ℝ (Y i)) : SeedTaperWindow P where
  lo i := W.lo (j i)
  hi := W.hi
  disk := Y
  lo_lt i := W.lo_lt (j i)
  hi_pos := W.hi_pos
  disk_open := hY
  disk_convex := hc

variable {f : K → Lift → ℝ} {j : P → K} {Y : P → Set (ℝ × ℝ)} {hY : ∀ i, IsOpen (Y i)}
  {hc : ∀ i, Convex ℝ (Y i)}

private theorem sub_mem (h : ∀ i, Y i ⊆ W.disk (j i)) {i : P} {q : Lift}
    (hq : q ∈ (outerChartSubWindow W j Y hY hc).dom i) : q ∈ W.dom (j i) :=
  ⟨⟨hq.1.1, h i hq.1.2⟩, hq.2⟩

/-- The class restricts to smaller disks over a family of charts. -/
theorem SeedTaperClass.outerChart_sub (hf : SeedTaperClass W f) (h : ∀ i, Y i ⊆ W.disk (j i)) :
    SeedTaperClass (outerChartSubWindow W j Y hY hc) fun i ↦ f (j i) := by
  intro n
  obtain ⟨hr, C, hC, b, hb⟩ := hf n
  exact ⟨⟨fun i ↦ (hr.smooth (j i)).mono fun q hq ↦ sub_mem h hq,
    fun i z hz ↦ hr.per₁ (j i) z ⟨hz.1, h i hz.2⟩, fun i z hz ↦ hr.per₂ (j i) z ⟨hz.1, h i hz.2⟩⟩,
    C, hC, b, fun i q hq ↦ hb (j i) q (sub_mem h hq)⟩

/-- A function which belongs to the class on two families of charts, after a restriction, belongs
to the class if every chart is in one of the families. -/
theorem SeedTaperClass.outerChart_glue (hr : SeedTaperReg W f) {j₁ : P₁ → K} {j₂ : P₂ → K}
    {Y₁ : P₁ → Set (ℝ × ℝ)} {Y₂ : P₂ → Set (ℝ × ℝ)} {o₁ : ∀ i, IsOpen (Y₁ i)}
    {o₂ : ∀ i, IsOpen (Y₂ i)} {c₁ : ∀ i, Convex ℝ (Y₁ i)} {c₂ : ∀ i, Convex ℝ (Y₂ i)}
    {g₁ : P₁ → Lift → ℝ} {g₂ : P₂ → Lift → ℝ}
    (h₁ : SeedTaperClass (outerChartSubWindow W j₁ Y₁ o₁ c₁) g₁)
    (h₂ : SeedTaperClass (outerChartSubWindow W j₂ Y₂ o₂ c₂) g₂)
    (hcov : ∀ k, (∃ i, j₁ i = k ∧ W.disk k ⊆ Y₁ i ∧ EqOn (f k) (g₁ i) (W.dom k)) ∨
      ∃ i, j₂ i = k ∧ W.disk k ⊆ Y₂ i ∧ EqOn (f k) (g₂ i) (W.dom k)) : SeedTaperClass W f := by
  intro n
  obtain ⟨-, C₁, hC₁, b₁, hb₁⟩ := h₁ n
  obtain ⟨-, C₂, hC₂, b₂, hb₂⟩ := h₂ n
  refine ⟨hr, C₁ + C₂, by positivity, b₁ + b₂, fun k q hq m hm ↦ ?_⟩
  have hw := W.one_le_wt hq
  have hw₀ := zero_le_one.trans hw
  have hcongr {g : Lift → ℝ} (h : EqOn (f k) g (W.dom k)) :
      iteratedFDeriv ℝ m (f k) q = iteratedFDeriv ℝ m g q :=
    ((h.eventuallyEq_of_mem ((W.isOpen_dom k).mem_nhds hq)).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
  rcases hcov k with ⟨i, rfl, hY, he⟩ | ⟨i, rfl, hY, he⟩
  · rw [hcongr he]
    refine (hb₁ i q ⟨⟨hq.1.1, hY hq.1.2⟩, hq.2⟩ m hm).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hC₂) (pow_le_pow_right₀ hw (Nat.le_add_right _ _))
      (pow_nonneg hw₀ _) (add_nonneg hC₁ hC₂)
  · rw [hcongr he]
    refine (hb₂ i q ⟨⟨hq.1.1, hY hq.1.2⟩, hq.2⟩ m hm).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hC₁) (pow_le_pow_right₀ hw (Nat.le_add_left _ _))
      (pow_nonneg hw₀ _) (add_nonneg hC₁ hC₂)

private def planar : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := !₂[y.1, y.2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c y := by ext i; fin_cases i <;> rfl

private theorem planar_small {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1 / 2) : ‖planar v‖ ≤ 3 / 4 := by
  have h₁ : ‖planar v‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := frameChart_pair_norm_sq v
  have h₂ : |v.1| ≤ 1 / 2 := (norm_fst_le v).trans hv
  have h₃ : |v.2| ≤ 1 / 2 := (norm_snd_le v).trans hv
  have h₄ := sq_le_sq' (abs_le.mp h₂).1 (abs_le.mp h₂).2
  have h₅ := sq_le_sq' (abs_le.mp h₃).1 (abs_le.mp h₃).2
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [h₁]
  linarith

/-- Unit steps into a planar disk. -/
private theorem planar_step {R : ℝ} (hR : 1 ≤ R) {y : ℝ × ℝ} (hy : ‖planar y‖ < R) {v : ℝ × ℝ}
    (hv : ‖v‖ ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖planar (y + s • ((-R⁻¹) • y + v))‖ < R := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have h₁ : y + s • ((-R⁻¹) • y + v) = (1 - s * R⁻¹) • y + s • v := by
    rw [smul_add, smul_smul, ← add_assoc, sub_smul, one_smul, mul_neg, neg_smul, sub_eq_add_neg]
  have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have h₂ : 0 ≤ 1 - s * R⁻¹ := by
    have := mul_le_mul hs.2 hinv (inv_pos.mpr hR₀).le zero_le_one
    linarith
  rcases eq_or_lt_of_le hs.1 with rfl | hs₀
  · simpa using hy
  have h₃ : ‖planar (y + s • ((-R⁻¹) • y + v))‖ ≤ (1 - s * R⁻¹) * ‖planar y‖ + s * ‖planar v‖ := by
    rw [h₁, map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h₂, Real.norm_of_nonneg hs.1]
  have h₄ : (1 - s * R⁻¹) * ‖planar y‖ ≤ (1 - s * R⁻¹) * R := mul_le_mul_of_nonneg_left hy.le h₂
  have h₅ : (1 - s * R⁻¹) * R = R - s := by
    field_simp
  have h₆ := mul_le_mul_of_nonneg_left (planar_small hv) hs.1
  linarith

/-- On the slices `|x| < 2` and planar disks of radius at least one, every point allows unit steps
into the domain. -/
theorem outerChartStarry_of_disk (hlo : ∀ k, W.lo k = -2) (hhi : W.hi = 2) {R : K → ℝ}
    (hR : ∀ k, 1 ≤ R k) (hdisk : ∀ k, W.disk k = {y | frameChartPlanarNorm y < R k}) :
    OuterChartStarry W := by
  intro k q hq
  have hx : -2 < q.1.1 ∧ q.1.1 < 2 := by
    have h₁ := hq.1.1
    rwa [hlo, hhi] at h₁
  have hy : ‖planar q.1.2‖ < R k := by
    have h₁ : q.1.2 ∈ W.disk k := hq.1.2
    rwa [hdisk] at h₁
  have hR₀ : 0 < R k := zero_lt_one.trans_le (hR k)
  obtain ⟨a, ha, hstep⟩ : ∃ a : ℝ, ‖a‖ ≤ 1 ∧ ∀ v : ℝ, ‖v‖ ≤ 1 / 2 → ∀ s ∈ Icc (0 : ℝ) 1,
      q.1.1 + s * (a + v) ∈ Ioo (-2 : ℝ) 2 := by
    rcases le_total 0 q.1.1 with h | h
    · refine ⟨-1, by norm_num, fun v hv s hs ↦ ?_⟩
      have hv' := abs_le.mp hv
      have h₁ := mul_le_mul_of_nonneg_left (show -1 + v ≤ 0 by linarith) hs.1
      have h₂ := mul_le_mul_of_nonneg_left (show 0 ≤ 1 - v by linarith) hs.1
      have h₃ := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 1 - v by linarith)
      constructor <;> linarith
    · refine ⟨1, by norm_num, fun v hv s hs ↦ ?_⟩
      have hv' := abs_le.mp hv
      have h₁ := mul_le_mul_of_nonneg_left (show 0 ≤ 1 + v by linarith) hs.1
      have h₂ := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 1 + v by linarith)
      constructor <;> linarith
  refine ⟨((a, (-(R k)⁻¹) • q.1.2), 0), ?_, fun v hv s hs ↦ ?_⟩
  · refine max_le (max_le ha ?_) (norm_zero.trans_le zero_le_one)
    rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hR₀.le, inv_mul_le_iff₀ hR₀, mul_one]
    have h₁ : ‖q.1.2‖ ≤ ‖planar q.1.2‖ := max_le
      (PiLp.norm_apply_le (planar q.1.2) 0) (PiLp.norm_apply_le (planar q.1.2) 1)
    exact h₁.trans hy.le
  · refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change q.1.1 + s * (a + v.1.1) ∈ Ioo (W.lo k) W.hi
      rw [hlo, hhi]
      exact hstep v.1.1 (((norm_fst_le v.1).trans (norm_fst_le v)).trans hv) s hs
    · change q.1.2 + s • ((-(R k)⁻¹) • q.1.2 + v.1.2) ∈ W.disk k
      rw [hdisk]
      exact planar_step (hR k) hy (((norm_snd_le v.1).trans (norm_fst_le v)).trans hv) hs

end NLW
