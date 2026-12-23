module

public import NLW.Acoustic.VanishCloseLowActualSystem

import all NLW.Acoustic.VanishCloseLowActualLinear
import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The calculus on fields with decay

Lemma 8.7. The spatial Fourier transform of a compactly supported field decays in the frequency at
each time but has no compact support. The estimate of the product of two operators extends to such
fields by a cutoff of the frequencies and a limit.

* `VanishCloseLowActualDecay`: fields with four powers of decay at each time.
* `VanishCloseLowActualLe.of_tendsto`: weighted bounds pass to pointwise limits.
* `exists_lowActual_symbol_comp_decay_le`: products of operators on fields with decay.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

/-- A measurable field with four powers of decay in the frequency at each time. -/
structure VanishCloseLowActualDecay (u : FT → ℂ) : Prop where
  measurable : Measurable u
  bound : ∀ t, ∃ B, ∀ ξ, J ξ ^ (4 : ℕ) * ‖u (t, ξ)‖ ≤ B

/-- Weighted bounds pass to pointwise limits. -/
theorem VanishCloseLowActualLe.of_tendsto {r C : ℝ} {F : ℕ → FT → ℂ} {f : FT → ℂ}
    (hF : ∀ n, Le r (F n) C) (hf : Measurable f)
    (hlim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) : Le r f C := by
  have hC : 0 ≤ C := (hF 0).nonneg
  have hm : Measurable (spatialFourierWeight r f) :=
    ((continuous_japaneseBracket_rpow r).measurable.comp measurable_snd).smul hf
  have hle (n : ℕ) : eLpNorm (spatialFourierWeight r (F n)) 2 MFT ≤ ENNReal.ofReal C := by
    have h := (hF n).le
    rw [← toReal_eLpNorm] at h
    exact (ENNReal.le_ofReal_iff_toReal_le (hF n).memLp.eLpNorm_ne_top hC).2 h
  have hfat : eLpNorm (spatialFourierWeight r f) 2 MFT ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hF n).memLp.aestronglyMeasurable) _
      hm.aestronglyMeasurable (.of_forall fun x ↦ (hlim x).const_smul _)).trans ?_
    exact Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      let ⟨n, hn⟩ := hb.exists
      hn.trans (hle n)
  have hfin : eLpNorm (spatialFourierWeight r f) 2 MFT < ⊤ := hfat.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf, (memLp_iff_eLpNorm_of_pos (by norm_num)).2 hfin, ?_⟩
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_le_of_le_ofReal hC hfat

namespace VanishCloseLowActualDecay

variable {u v : FT → ℂ}

theorem bounded (h : VanishCloseLowActualDecay u) : VanishCloseLowActualBounded u := by
  refine ⟨h.measurable, fun t ↦ ?_⟩
  obtain ⟨B, hB⟩ := h.bound t
  refine ⟨B, fun ξ ↦ (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (hB ξ)⟩
  exact one_le_pow₀ (one_le_japaneseBracket ξ)

theorem add (h : VanishCloseLowActualDecay u) (h' : VanishCloseLowActualDecay v) :
    VanishCloseLowActualDecay fun x ↦ u x + v x := by
  refine ⟨h.measurable.add h'.measurable, fun t ↦ ?_⟩
  obtain ⟨B, hB⟩ := h.bound t
  obtain ⟨B', hB'⟩ := h'.bound t
  refine ⟨B + B', fun ξ ↦ ?_⟩
  have hJ := pow_pos (japaneseBracket_pos ξ) 4
  calc _ ≤ J ξ ^ (4 : ℕ) * (‖u (t, ξ)‖ + ‖v (t, ξ)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hJ.le
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hB ξ) (hB' ξ)

/-- Fields which are bounded by a field with decay at each time. -/
theorem of_norm_le (h : VanishCloseLowActualDecay u) (hv : Measurable v)
    (hle : ∀ t, ∃ C, ∀ ξ, ‖v (t, ξ)‖ ≤ C * ‖u (t, ξ)‖) : VanishCloseLowActualDecay v := by
  refine ⟨hv, fun t ↦ ?_⟩
  obtain ⟨B, hB⟩ := h.bound t
  obtain ⟨C, hC⟩ := hle t
  refine ⟨|C| * B, fun ξ ↦ ?_⟩
  have hJ := (pow_pos (japaneseBracket_pos ξ) 4).le
  calc _ ≤ J ξ ^ (4 : ℕ) * (|C| * ‖u (t, ξ)‖) := mul_le_mul_of_nonneg_left
        ((hC ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) hJ
    _ = |C| * (J ξ ^ (4 : ℕ) * ‖u (t, ξ)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB ξ) (abs_nonneg C)

/-- The cutoff of a field to the frequencies with `⟨ξ⟩ ≤ n`. -/
private def truncate (u : FT → ℂ) (n : ℕ) : FT → ℂ := {x : FT | J x.2 ≤ n}.indicator u

private theorem measurableSet_truncate (n : ℕ) : MeasurableSet {x : FT | J x.2 ≤ n} :=
  measurableSet_le (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
    measurable_const

private theorem norm_truncate_le (u : FT → ℂ) (n : ℕ) (x : FT) : ‖truncate u n x‖ ≤ ‖u x‖ :=
  norm_indicator_le_norm_self _ _

private theorem truncate_slices (h : VanishCloseLowActualDecay u) (n : ℕ) :
    VanishCloseLowActualSlices (truncate u n) := fun t ↦ by
  obtain ⟨B, hB⟩ := h.bounded.bound t
  refine ⟨n, B, fun ξ ↦ ⟨(norm_truncate_le u n _).trans (hB ξ), fun hξ ↦ ?_⟩⟩
  exact indicator_of_notMem (fun hm ↦ (hξ.trans_le (norm_le_japaneseBracket ξ)).not_ge hm) _

private theorem tendsto_truncate (u : FT → ℂ) (x : FT) :
    Tendsto (fun n ↦ truncate u n x) atTop (𝓝 (u x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈J x.2⌉₊] with n hn
  exact (indicator_of_mem (show x ∈ {x : FT | J x.2 ≤ n} from
    (Nat.le_ceil _).trans (Nat.cast_le.2 hn)) u).symm

private theorem le_truncate {r C : ℝ} (hu : Le r u C) (n : ℕ) : Le r (truncate u n) C := by
  have h := hu.of_norm_le (r' := r) (hu.measurable.indicator (measurableSet_truncate n))
    zero_le_one fun x ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (norm_truncate_le u n x)
        (Real.rpow_nonneg (japaneseBracket_pos x.2).le r)
  rwa [one_mul] at h

/-- The operators converge pointwise under the cutoff of the frequencies. -/
private theorem tendsto_op {q : Sym} {j C : ℝ} (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 4)
    {F : ℕ → FT → ℂ} {f : FT → ℂ} (hF : ∀ n, Measurable (F n)) {t B : ℝ}
    (hB : ∀ n ξ, ‖F n (t, ξ)‖ ≤ B)
    (hlim : ∀ ξ, Tendsto (fun n ↦ F n (t, ξ)) atTop (𝓝 (f (t, ξ)))) (ξ : Space) :
    Tendsto (fun n ↦ vanishCloseLowActualOp q (F n) (t, ξ)) atTop
      (𝓝 (vanishCloseLowActualOp q f (t, ξ))) := by
  have h₁ : Measurable fun z : Space ↦ (z, ξ - (1 / 2 : ℝ) • z) := by fun_prop
  have h₂ : Measurable fun z : Space ↦ (t, ξ - z) := by fun_prop
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ (2 * J z) ^ (8 : ℕ) * (C * J ξ ^ (8 : ℕ) * B))
    (fun n ↦ (((hq.slice t).comp h₁).mul ((hF n).comp h₂)).aestronglyMeasurable)
    (integrable_lowActual_bracket_pow_eight.mul_const _) (fun n ↦ .of_forall fun z ↦ ?_)
    (.of_forall fun z ↦ (hlim (ξ - z)).const_mul _)
  change ‖q t z (ξ - (1 / 2 : ℝ) • z) * F n (t, ξ - z)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul ((hq.norm_le _ _ _).trans (mul_le_mul_of_nonneg_left
    (bracket_midpoint_rpow_le (hj.trans (by norm_num)) z ξ) hq.nonneg)) (hB n _) (norm_nonneg _)
      (mul_nonneg hq.nonneg (by positivity [japaneseBracket_pos z, japaneseBracket_pos ξ])))
        |>.trans_eq ?_
  ring

private theorem midpoint_decay_le {j : ℝ} (hj : |j| ≤ 4) (z ξ : Space) :
    J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ (2 * J z) ^ (8 : ℕ) * J (ξ - z) ^ (4 : ℕ) := by
  have hz := one_le_japaneseBracket z
  have h₃ : ξ - (1 / 2 : ℝ) • z = (ξ - z) - (1 / 2 : ℝ) • (-z) := by
    rw [smul_neg, sub_neg_eq_add]
    module
  have h₂ : J (ξ - (1 / 2 : ℝ) • z) ≤ (2 * J z) * J (ξ - z) := by
    rw [h₃]
    refine (bracket_midpoint_le (-z) (ξ - z)).trans_eq ?_
    rw [show J (-z) = J z by simp only [japaneseBracket, norm_neg]]
  have h₅ := one_le_japaneseBracket (ξ - (1 / 2 : ℝ) • z)
  have h₆ := japaneseBracket_pos (ξ - z)
  calc J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ J (ξ - (1 / 2 : ℝ) • z) ^ ((4 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h₅ ((le_abs_self j).trans (by exact_mod_cast hj))
    _ = J (ξ - (1 / 2 : ℝ) • z) ^ (4 : ℕ) := Real.rpow_natCast _ _
    _ ≤ ((2 * J z) * J (ξ - z)) ^ (4 : ℕ) := pow_le_pow_left₀ (zero_le_one.trans h₅) h₂ _
    _ = (2 * J z) ^ (4 : ℕ) * J (ξ - z) ^ (4 : ℕ) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hz]) (by norm_num))
      (by positivity)

/-- The image of a field with decay under an operator of order at most four is bounded. -/
private theorem norm_op_le {q : Sym} {j C : ℝ} (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 4)
    {F : FT → ℂ} {t B : ℝ} (hB : ∀ ξ, J ξ ^ (4 : ℕ) * ‖F (t, ξ)‖ ≤ B) (ξ : Space) :
    ‖vanishCloseLowActualOp q F (t, ξ)‖ ≤ ∫ z : Space, (2 * J z) ^ (8 : ℕ) * (C * B) ∂ν₀ := by
  refine norm_integral_le_of_norm_le (integrable_lowActual_bracket_pow_eight.mul_const _)
    (.of_forall fun z ↦ ?_)
  change ‖q t z (ξ - (1 / 2 : ℝ) • z) * F (t, ξ - z)‖ ≤ _
  have hz := japaneseBracket_pos z
  rw [norm_mul]
  calc _ ≤ (C * ((2 * J z) ^ (8 : ℕ) * J (ξ - z) ^ (4 : ℕ))) * ‖F (t, ξ - z)‖ :=
        mul_le_mul_of_nonneg_right ((hq.norm_le _ _ _).trans
          (mul_le_mul_of_nonneg_left (midpoint_decay_le hj z ξ) hq.nonneg)) (norm_nonneg _)
    _ = (2 * J z) ^ (8 : ℕ) * (C * (J (ξ - z) ^ (4 : ℕ) * ‖F (t, ξ - z)‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) hq.nonneg) (by positivity)

/-- An operator of order at most four maps fields with decay to bounded fields. -/
theorem op {q : Sym} {j C : ℝ} (h : VanishCloseLowActualDecay u)
    (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 4) :
    VanishCloseLowActualBounded (vanishCloseLowActualOp q u) :=
  ⟨measurable_vanishCloseLowActualOp hq.measurable h.measurable, fun t ↦
    let ⟨_, hB⟩ := h.bound t
    ⟨_, norm_op_le hq hj hB⟩⟩

private theorem tendsto_op_truncate {q : Sym} {j C : ℝ} (h : VanishCloseLowActualDecay u)
    (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 4) (x : FT) :
    Tendsto (fun n ↦ vanishCloseLowActualOp q (truncate u n) x) atTop
      (𝓝 (vanishCloseLowActualOp q u x)) := by
  obtain ⟨B, hB⟩ := h.bounded.bound x.1
  exact tendsto_op hq hj (fun n ↦ h.measurable.indicator (measurableSet_truncate n))
    (fun n ξ ↦ (norm_truncate_le u n _).trans (hB ξ)) (fun ξ ↦ tendsto_truncate u _) x.2

private theorem tendsto_op_op_truncate {q f : Sym} {j k C D : ℝ} (h : VanishCloseLowActualDecay u)
    (hq : VanishCloseLowActualFamily q j C) (hf : VanishCloseLowActualFamily f k D) (hj : |j| ≤ 4)
    (hk : |k| ≤ 4) (x : FT) :
    Tendsto (fun n ↦ vanishCloseLowActualOp q (vanishCloseLowActualOp f (truncate u n)) x) atTop
      (𝓝 (vanishCloseLowActualOp q (vanishCloseLowActualOp f u) x)) := by
  obtain ⟨B, hB⟩ := h.bound x.1
  refine tendsto_op (t := x.1) hq hj (fun n ↦ measurable_vanishCloseLowActualOp hf.measurable
    (h.measurable.indicator (measurableSet_truncate n)))
    (fun n ↦ norm_op_le hf hk fun ξ ↦ (mul_le_mul_of_nonneg_left (norm_truncate_le u n _)
      (pow_pos (japaneseBracket_pos ξ) 4).le).trans (hB ξ))
    (fun ξ ↦ tendsto_op_truncate h hf hk _) x.2

end VanishCloseLowActualDecay

/-- The product of two symbols on fields with decay, with an error of one order less. -/
theorem exists_lowActual_symbol_comp_decay_le {K : Set Space} {y₀ : Space} (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) {j k r r' M : ℝ} (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hjk : |j + k| ≤ 4) (hr : r' = r + (j + k - 1)) (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualSymbol K y₀ j M a →
      VanishCloseLowActualSymbol K y₀ k M b → VanishCloseLowActualDecay u → Le r' u ε → Le r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ (fun t y ξ ↦ a t y ξ * b t y ξ) u x) (C * ε) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_symbol_comp_le hK hy₀ hM hj hk hr hrr
  refine ⟨C, hC₀, fun {a b u ε} ha hb hud hu ↦ ?_⟩
  obtain ⟨_, _, hA⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  obtain ⟨_, _, hB⟩ := exists_lowActual_family hK hy₀ (j := k) hM
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j + k) (ha.mul hb).nonneg
  have hj' : |j| ≤ 4 := abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hk' : |k| ≤ 4 := abs_le.2 ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  refine .of_tendsto (fun n ↦ hC ha hb (hud.truncate_slices n)
    (VanishCloseLowActualDecay.le_truncate hu n)) ?_ fun x ↦ ?_
  · exact (measurable_vanishCloseLowActualOp (hA _ ha).measurable (hud.op (hB _ hb) hk').measurable).sub
      (measurable_vanishCloseLowActualOp (hD _ (ha.mul hb)).measurable hud.measurable)
  · exact (hud.tendsto_op_op_truncate (hA _ ha) (hB _ hb) hj' hk' x).sub
      (hud.tendsto_op_truncate (hD _ (ha.mul hb)) hjk x)

end NLW
