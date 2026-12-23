module

public import NLW.Acoustic.SeedTaperRadial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The potential of a layer velocity

Section 4.2: the potential of the layer is the radial integral of half the graph speed times the
velocity, from the left end. This file defines the integral of `R̂₀ f` divided by `R̂₀`, with `R̂₀`
of (4.11), from one unit inside the logarithmic interval, and proves the bound of its values by a
power of the weight. All derivatives are treated in `SeedTaperPotential`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

section Scalar

variable {γ c D hi : ℝ}

private theorem root_mono (hγ : 0 < γ) : StrictMono (layerRoot γ) :=
  strictMono_of_deriv_pos fun _ ↦ (deriv_layer_root_mem_Ioo hγ).1

private theorem continuous_root (hγ : 0 < γ) : Continuous (layerRoot γ) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (hasDerivAt_layer_root hγ).continuousAt

private theorem root_ratio (hc : 0 < c) (hγ : c ≤ γ) {a r : ℝ} (hra : r ≤ a) (har : a ≤ r + 1) :
    layerRoot γ a ≤ Real.exp (1 / c) * layerRoot γ r := by
  have h0 := hc.trans_le hγ
  have ha := layer_root_add_mul_log (r := a) h0
  have hr := layer_root_add_mul_log (r := r) h0
  have hm := (root_mono h0).monotone hra
  have hpa := layer_root_pos (r := a) h0
  have hpr := layer_root_pos (r := r) h0
  have h1 : Real.log (layerRoot γ a) - Real.log (layerRoot γ r) ≤ 1 / c := by
    have h2 : γ * (Real.log (layerRoot γ a) - Real.log (layerRoot γ r)) ≤ 1 := by
      linarith only [ha, hr, hm, har]
    have h3 : Real.log (layerRoot γ a) - Real.log (layerRoot γ r) ≤ 1 / γ := by
      rw [le_div_iff₀ h0, mul_comm]
      exact h2
    exact h3.trans (one_div_le_one_div_of_le hc hγ)
  rw [← Real.exp_log hpa, ← Real.exp_log hpr, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [h1]

private theorem integral_root_right_le (hc : 0 < c) (hhi : 0 < hi) (hcD : 0 < D) (b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ γ a r : ℝ, c ≤ γ → γ ≤ D → a ≤ r → r < hi →
      ∫ s in a..r, layerRoot γ s * (1 + hi - s) ^ b ≤
        C * (layerRoot γ r * (1 + hi - r) ^ b) := by
  let B := D + Real.exp (hi / c)
  have hB : 0 < B := add_pos hcD (Real.exp_pos _)
  have hslope (γ s : ℝ) (hγ : c ≤ γ) (hγD : γ ≤ D) (hs : s < hi) :
      layerRoot γ s ≤ B * (layerRoot γ s / (γ + layerRoot γ s)) := by
    have h0 := hc.trans_le hγ
    have hp := layer_root_pos (r := s) h0
    have h1 : layerRoot γ s ≤ Real.exp (hi / c) := by
      refine (layer_root_le_exp h0).trans (Real.exp_le_exp.mpr ?_)
      rcases le_total s 0 with h2 | h2
      · exact (div_nonpos_of_nonpos_of_nonneg h2 h0.le).trans (div_nonneg hhi.le hc.le)
      · exact div_le_div₀ hhi.le hs.le hc hγ
    rw [mul_div_assoc', le_div_iff₀ (add_pos h0 hp), mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add hγD h1) hp.le
  induction b with
  | zero =>
    refine ⟨B, hB.le, fun γ a r hγ hγD har hr ↦ ?_⟩
    have h0 := hc.trans_le hγ
    have hd (s : ℝ) := hasDerivAt_layer_root (r := s) h0
    have hcd : Continuous fun s ↦ layerRoot γ s / (γ + layerRoot γ s) :=
      (continuous_root h0).div (continuous_const.add (continuous_root h0)) fun s ↦
        (add_pos h0 (layer_root_pos h0)).ne'
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := r)
      (fun s _ ↦ hd s) (hcd.intervalIntegrable _ _)
    calc
      _ ≤ ∫ s in a..r, B * (layerRoot γ s / (γ + layerRoot γ s)) := by
        refine intervalIntegral.integral_mono_on har
          (((continuous_root h0).mul (by fun_prop)).intervalIntegrable _ _)
          ((hcd.const_mul B).intervalIntegrable _ _) fun s hs ↦ ?_
        rw [pow_zero, mul_one]
        exact hslope γ s hγ hγD (hs.2.trans_lt hr)
      _ = B * (layerRoot γ r - layerRoot γ a) := by
        rw [intervalIntegral.integral_const_mul, h1]
      _ ≤ _ := by
        rw [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (layer_root_pos h0).le) hB.le
  | succ b ih =>
    obtain ⟨C, hC, hb⟩ := ih
    refine ⟨B + B * (b + 1) * C, by positivity, fun γ a r hγ hγD har hr ↦ ?_⟩
    have h0 := hc.trans_le hγ
    have hw (s : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 + hi - s) ^ (b + 1))
        (-((b + 1 : ℝ) * (1 + hi - s) ^ b)) s := by
      have h1 := ((hasDerivAt_id' s).const_sub (1 + hi)).pow (b + 1)
      refine HasDerivAt.congr_deriv (f := fun s : ℝ ↦ (1 + hi - s) ^ (b + 1)) h1 ?_
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_neg, mul_one]
    have hd (s : ℝ) := (hasDerivAt_layer_root (r := s) h0).mul (hw s)
    have hcd : Continuous fun s ↦ layerRoot γ s / (γ + layerRoot γ s) :=
      (continuous_root h0).div (continuous_const.add (continuous_root h0)) fun s ↦
        (add_pos h0 (layer_root_pos h0)).ne'
    have hcu := continuous_root h0
    have hcF : Continuous fun s ↦ layerRoot γ s / (γ + layerRoot γ s) * (1 + hi - s) ^ (b + 1) +
        layerRoot γ s * -((b + 1 : ℝ) * (1 + hi - s) ^ b) := by fun_prop
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := r)
      (fun s _ ↦ hd s) (hcF.intervalIntegrable _ _)
    have hcg : Continuous fun s ↦ layerRoot γ s * (1 + hi - s) ^ b := by fun_prop
    have hwr : 1 ≤ 1 + hi - r := by linarith only [hr]
    have hwa : 0 ≤ 1 + hi - a := by linarith only [hwr, har]
    calc
      _ ≤ ∫ s in a..r, (B * (layerRoot γ s / (γ + layerRoot γ s) * (1 + hi - s) ^ (b + 1) +
          layerRoot γ s * -((b + 1 : ℝ) * (1 + hi - s) ^ b)) +
            B * (b + 1) * (layerRoot γ s * (1 + hi - s) ^ b)) := by
        refine intervalIntegral.integral_mono_on har
          ((hcu.mul (by fun_prop)).intervalIntegrable _ _)
          (((hcF.const_mul B).add (hcg.const_mul _)).intervalIntegrable _ _) fun s hs ↦ ?_
        have h2 := mul_le_mul_of_nonneg_right (hslope γ s hγ hγD (hs.2.trans_lt hr))
          (pow_nonneg (show 0 ≤ 1 + hi - s by linarith only [hs.2, hwr]) (b + 1))
        refine h2.trans_eq ?_
        ring
      _ = B * (layerRoot γ r * (1 + hi - r) ^ (b + 1) - layerRoot γ a * (1 + hi - a) ^ (b + 1)) +
          B * (b + 1) * ∫ s in a..r, layerRoot γ s * (1 + hi - s) ^ b := by
        rw [intervalIntegral.integral_add ((hcF.const_mul B).intervalIntegrable _ _)
          ((hcg.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, h1]
        rfl
      _ ≤ B * (layerRoot γ r * (1 + hi - r) ^ (b + 1)) +
          B * (b + 1) * (C * (layerRoot γ r * (1 + hi - r) ^ (b + 1))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg
          (layer_root_pos h0).le (pow_nonneg hwa _))) hB.le)
          (mul_le_mul_of_nonneg_left ((hb γ a r hγ hγD har hr).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hwr (Nat.le_succ b)) (layer_root_pos h0).le) hC)) (by positivity))
      _ = _ := by ring

private theorem integral_root_left_le (hc : 0 < c) (b : ℕ) {γ a r : ℝ} (hγ : c ≤ γ) (hra : r ≤ a)
    (har : a ≤ r + 1) (ha : a < hi) :
    ∫ s in r..a, layerRoot γ s * (1 + hi - s) ^ b ≤
      Real.exp (1 / c) * (layerRoot γ r * (1 + hi - r) ^ b) := by
  have h0 := hc.trans_le hγ
  have hcu := continuous_root h0
  have hpos := layer_root_pos (r := r) h0
  have hw : 0 ≤ (1 + hi - r) ^ b := pow_nonneg (by linarith only [hra, ha]) b
  calc
    _ ≤ ∫ _s in r..a, Real.exp (1 / c) * layerRoot γ r * (1 + hi - r) ^ b := by
      refine intervalIntegral.integral_mono_on hra
        ((hcu.mul (by fun_prop)).intervalIntegrable _ _) intervalIntegrable_const fun s hs ↦ ?_
      refine mul_le_mul ((root_ratio hc hγ hs.1 (hs.2.trans har)))
        (pow_le_pow_left₀ (by linarith only [hs.2, ha]) (by linarith only [hs.1]) _)
        (pow_nonneg (by linarith only [hs.2, ha]) _) (by positivity)
    _ = (a - r) * (Real.exp (1 / c) * layerRoot γ r * (1 + hi - r) ^ b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 1 * (Real.exp (1 / c) * layerRoot γ r * (1 + hi - r) ^ b) :=
      mul_le_mul_of_nonneg_right (by linarith only [har]) (by positivity)
    _ = _ := by ring

end Scalar

variable {K : Type*} {W : SeedTaperWindow K} {f Γ : K → Lift → ℝ} {n : ℕ}

/-- The left end of integration, one unit inside the radial interval. -/
@[expose] def SeedTaperWindow.start (W : SeedTaperWindow K) (k : K) : ℝ := W.lo k + 1

theorem SeedTaperWindow.start_mem (W : SeedTaperWindow K) (k : K) :
    W.start k ∈ Ioo (W.lo k) W.hi := by
  have h1 := W.lo_lt k
  have h2 := W.hi_pos
  unfold start
  exact ⟨by linarith only, by linarith only [h1, h2]⟩

/-- The integral of the leading velocity times a function, divided by the leading velocity. For `f =
d_B u/(2 R̂₀)` this is the potential of `u` divided by `R̂₀`. -/
@[expose] def seedTaperTail (W : SeedTaperWindow K) (Γ f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (seedTaperRoot Γ k q)⁻¹ * ∫ s in W.start k..q.1.1,
    seedTaperRoot Γ k ((s, q.1.2), q.2) * f k ((s, q.1.2), q.2)

/-- The potential divided by the leading velocity grows at most like a power of
the weight. -/
theorem SeedTaperJets.tail_zero (hf : SeedTaperJets W 0 f) (h : SeedTaperGap W Γ)
    (hr : SeedTaperReg W (seedTaperTail W Γ f)) : SeedTaperJets W 0 (seedTaperTail W Γ f) := by
  obtain ⟨C, hC, b, hb⟩ := hf.exists_abs_le
  obtain ⟨c, hc, hlow⟩ := h.exists_lower
  obtain ⟨D, hD, hup⟩ := h.exists_upper
  obtain ⟨M, hM, hright⟩ := integral_root_right_le hc W.hi_pos hD b
  refine seedTaperJets_zero_of_abs_le hr (C := C * (M + Real.exp (1 / c))) (by positivity) b
    fun k q hq ↦ ?_
  have hpos := h.root_pos hq
  have hw : 0 ≤ W.wt q ^ b := pow_nonneg (zero_le_one.trans (W.one_le_wt hq)) _
  have hline (s : ℝ) (hs : s ∈ Ioo (W.lo k) W.hi) : ((s, q.1.2), q.2) ∈ W.dom k :=
    ⟨⟨hs, hq.1.2⟩, mem_univ _⟩
  have hroot (s : ℝ) (hs : s ∈ Ioo (W.lo k) W.hi) :
      seedTaperRoot Γ k ((s, q.1.2), q.2) = layerRoot (Γ k q) s :=
    congrArg (layerRoot · s) (h.indep k _ (hline s hs) q hq rfl)
  have hγ := h.pos hq
  have hcu := continuous_root hγ
  have hbound (s : ℝ) (hs : s ∈ Ioo (W.lo k) W.hi) :
      ‖seedTaperRoot Γ k ((s, q.1.2), q.2) * f k ((s, q.1.2), q.2)‖ ≤
        C * (layerRoot (Γ k q) s * (1 + W.hi - s) ^ b) := by
    rw [hroot s hs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (layer_root_pos hγ), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb k _ (hline s hs)) (layer_root_pos hγ).le
  have hmain : |∫ s in W.start k..q.1.1,
      seedTaperRoot Γ k ((s, q.1.2), q.2) * f k ((s, q.1.2), q.2)| ≤
        C * (M + Real.exp (1 / c)) * (seedTaperRoot Γ k q * W.wt q ^ b) := by
    have hst := W.start_mem k
    have hint (a r : ℝ) : IntervalIntegrable
        (fun s ↦ C * (layerRoot (Γ k q) s * (1 + W.hi - s) ^ b)) volume a r :=
      (continuous_const.mul (hcu.mul (by fun_prop))).intervalIntegrable _ _
    have hnn : 0 ≤ seedTaperRoot Γ k q * W.wt q ^ b := mul_nonneg hpos.le hw
    rcases le_total (W.start k) q.1.1 with h1 | h1
    · have h2 := intervalIntegral.norm_integral_le_of_norm_le h1
        (Eventually.of_forall fun s hs ↦ hbound s ⟨hst.1.trans hs.1, hs.2.trans_lt hq.1.1.2⟩)
        (hint _ _)
      rw [intervalIntegral.integral_const_mul] at h2
      refine h2.trans ?_
      have h3 := hright (Γ k q) (W.start k) q.1.1 (hlow k q hq) (hup k q hq) h1 hq.1.1.2
      refine (mul_le_mul_of_nonneg_left h3 hC).trans ?_
      change C * (M * (seedTaperRoot Γ k q * W.wt q ^ b)) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) hC) hnn
    · rw [intervalIntegral.integral_symm, abs_neg]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le h1
        (Eventually.of_forall fun s hs ↦ hbound s ⟨hq.1.1.1.trans hs.1, hs.2.trans_lt hst.2⟩)
        (hint _ _)
      rw [intervalIntegral.integral_const_mul] at h2
      refine h2.trans ?_
      have h4 : W.start k ≤ q.1.1 + 1 := by
        have h5 : W.lo k < q.1.1 := hq.1.1.1
        unfold SeedTaperWindow.start
        linarith only [h5]
      have h3 := integral_root_left_le (hi := W.hi) hc b (hlow k q hq) h1 h4 hst.2
      refine (mul_le_mul_of_nonneg_left h3 hC).trans ?_
      change C * (Real.exp (1 / c) * (seedTaperRoot Γ k q * W.wt q ^ b)) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hM) hC) hnn
  unfold seedTaperTail
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  refine hmain.trans_eq ?_
  ring

end NLW
