module

public import NLW.Acoustic.OuterChartDataLandau
public import NLW.Acoustic.SeedTaperDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small functions of the class

A function of the class whose values are bounded by a power of `ε` has derivatives bounded by
every smaller power, with constants which depend on the order. The proof interpolates in one
direction at a time. The domains may have a boundary: from every point one can move by a unit step
into the domain, in an open set of directions.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f : K → Lift → ℝ} {ε : K → ℝ}

/-- From every point of the domains one can move by a unit step into the domain, in all
directions near one direction. -/
@[expose] def OuterChartStarry (W : SeedTaperWindow K) : Prop :=
  ∀ k, ∀ q ∈ W.dom k, ∃ n : Lift, ‖n‖ ≤ 1 ∧ ∀ v : Lift, ‖v‖ ≤ 1 / 2 → ∀ s ∈ Icc (0 : ℝ) 1,
    q + s • (n + v) ∈ W.dom k

/-- The derivatives along a segment. -/
private def segment (f : Lift → ℝ) (q w : Lift) (j : ℕ) (s : ℝ) : ℝ :=
  iteratedFDeriv ℝ j f (q + s • w) fun _ ↦ w

private theorem segment_hasDerivAt {g : Lift → ℝ} {q w : Lift} {s : ℝ}
    (hg : ContDiffAt ℝ ∞ g (q + s • w)) (j : ℕ) :
    HasDerivAt (segment g q w j) (segment g q w (j + 1) s) s := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ q + s • w) w s := by
    have h₂ := ((hasDerivAt_id' s).smul_const w).const_add q
    rwa [one_smul] at h₂
  have h₂ : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (q + s • w) :=
    (hg.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).differentiableAt (by simp)
  have h₃ := h₂.hasFDerivAt.comp_hasDerivAt s h₁
  have h₄ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ Lift) ℝ
    (fun _ ↦ w)).hasFDerivAt.comp_hasDerivAt s h₃
  have h₅ : segment g q w (j + 1) s =
      fderiv ℝ (iteratedFDeriv ℝ j g) (q + s • w) w fun _ ↦ w :=
    iteratedFDeriv_succ_apply_left _
  rw [h₅]
  exact h₄

private theorem segment_one (g : Lift → ℝ) (q w : Lift) : segment g q w 1 0 = fderiv ℝ g q w := by
  unfold segment
  rw [zero_smul, add_zero, iteratedFDeriv_one_apply]

private theorem abs_segment_le (g : Lift → ℝ) (q w : Lift) (j : ℕ) (s : ℝ) {C : ℝ}
    (hC : ‖iteratedFDeriv ℝ j g (q + s • w)‖ ≤ C) (hw : ‖w‖ ≤ 2) :
    |segment g q w j s| ≤ C * 2 ^ j := by
  refine ((iteratedFDeriv ℝ j g (q + s • w)).le_opNorm _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul hC (pow_le_pow_left₀ (norm_nonneg _) hw j) (by positivity)
    ((norm_nonneg _).trans hC)

/-- One derivative loses an arbitrarily small power of `ε`. -/
private theorem exists_dir_le (hf : SeedTaperClass W f) (hε : ∀ k, 0 < ε k ∧ ε k ≤ 1)
    (hstar : OuterChartStarry W) {B : ℝ} (hB : ∀ k, ∀ q ∈ W.dom k, W.wt q ≤ B) {b σ C : ℝ}
    (hσ : 0 < σ) (hC : ∀ k, ∀ q ∈ W.dom k, |f k q| ≤ C * ε k ^ b) (d : Lift) :
    ∃ C', ∀ k, ∀ q ∈ W.dom k, |seedTaperDir d f k q| ≤ C' * ε k ^ (b - σ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (b / σ)
  have hM' : b ≤ σ * M := by
    rw [div_le_iff₀ hσ] at hM
    linarith
  obtain ⟨L, hL, hlandau⟩ := exists_outerChart_landau M
  obtain ⟨-, A, hA, a, hbound⟩ := hf (M + 1)
  let A' := A * max B 0 ^ a * 2 ^ (M + 1)
  have hA' : 0 ≤ A' := by positivity
  let C₁ := L * (2 * |C| + A')
  -- The derivative in the admissible directions.
  have key : ∀ k, ∀ q ∈ W.dom k, ∀ w : Lift, ‖w‖ ≤ 2 → (∀ s ∈ Icc (0 : ℝ) 1, q + s • w ∈ W.dom k) →
      |fderiv ℝ (f k) q w| ≤ C₁ * ε k ^ (b - σ) := by
    intro k q hq w hw hmem
    have hεk := hε k
    let h := ε k ^ σ / 2
    have hh : 0 < h := half_pos (Real.rpow_pos_of_pos hεk.1 _)
    have hh₁ : h ≤ 1 / 2 := by
      have := Real.rpow_le_one hεk.1.le hεk.2 hσ.le
      change ε k ^ σ / 2 ≤ 1 / 2
      linarith
    have h₁ := hlandau (segment (f k) q w) (η := |C| * ε k ^ b) (K := A') hh hh₁
      (fun j _ s hs ↦ (segment_hasDerivAt (hf.reg.contDiffAt (hmem s hs)) j).hasDerivWithinAt)
      (fun s hs ↦ by
        have h₂ : segment (f k) q w 0 s = f k (q + s • w) := iteratedFDeriv_zero_apply _
        rw [h₂]
        exact (hC k _ (hmem s hs)).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg hεk.1.le _)))
      (fun s hs ↦ by
        have hq' := hmem s hs
        refine abs_segment_le (f k) q w (M + 1) s ((hbound k _ hq' (M + 1) le_rfl).trans ?_) hw
        have h₂ := zero_le_one.trans (W.one_le_wt hq')
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂
          ((hB k _ hq').trans (le_max_left _ _)) a) hA) 0 ⟨le_rfl, zero_le_one⟩
    rw [segment_one] at h₁
    refine h₁.trans ?_
    have h₂ : |C| * ε k ^ b / h = 2 * |C| * ε k ^ (b - σ) := by
      have h₃ := (Real.rpow_pos_of_pos hεk.1 σ).ne'
      change |C| * ε k ^ b / (ε k ^ σ / 2) = _
      rw [Real.rpow_sub hεk.1]
      field_simp
    have h₃ : h ^ M ≤ ε k ^ (b - σ) := by
      have h₄ : h ^ M ≤ (ε k ^ σ) ^ M :=
        pow_le_pow_left₀ hh.le (half_le_self (Real.rpow_nonneg hεk.1.le _)) M
      refine h₄.trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hεk.1.le]
      exact Real.rpow_le_rpow_of_exponent_ge hεk.1 hεk.2 (by linarith)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hA'
    change _ ≤ L * (2 * |C| + A') * ε k ^ (b - σ)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hL)
    rw [h₂, add_mul]
    linarith
  -- A general direction is a multiple of a difference of two admissible ones.
  refine ⟨2 * (‖d‖ + 1) * (C₁ + C₁), fun k q hq ↦ ?_⟩
  obtain ⟨n, hn, hstep⟩ := hstar k q hq
  let c := 2 * (‖d‖ + 1)
  have hc : 0 < c := by positivity
  let v : Lift := c⁻¹ • d
  have hv : ‖v‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    change ‖d‖ ≤ 2 * (‖d‖ + 1) * (1 / 2)
    linarith
  have h0 : ‖(0 : Lift)‖ ≤ 1 / 2 := by
    rw [norm_zero]
    norm_num
  have h₁ := key k q hq (n + v) ((norm_add_le _ _).trans (by linarith)) (hstep v hv)
  have h₂ := key k q hq (n + 0) ((norm_add_le _ _).trans (by linarith)) (hstep 0 h0)
  have h₃ : fderiv ℝ (f k) q d = c * (fderiv ℝ (f k) q (n + v) - fderiv ℝ (f k) q (n + 0)) := by
    rw [← map_sub, add_sub_add_left_eq_sub, sub_zero, map_smul, smul_eq_mul,
      mul_inv_cancel_left₀ hc.ne']
  change |fderiv ℝ (f k) q d| ≤ _
  rw [h₃, abs_mul, abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) hc.le).trans_eq ?_
  change 2 * (‖d‖ + 1) * _ = _
  ring

/-- A function of the class with values `O(ε^b)`, `b > m`, `0 < ε ≤ 1`, divided by `ε^m`, belongs to the
class.
The weight is bounded on the domains, and the domains allow unit steps. -/
theorem SeedTaperClass.outerChart_div_pow (hf : SeedTaperClass W f)
    (hε : ∀ k, 0 < ε k ∧ ε k ≤ 1) (hstar : OuterChartStarry W) {B : ℝ}
    (hB : ∀ k, ∀ q ∈ W.dom k, W.wt q ≤ B) {b C : ℝ} {m : ℕ} (hm : (m : ℝ) < b)
    (hC : ∀ k, ∀ q ∈ W.dom k, |f k q| ≤ C * ε k ^ b) :
    SeedTaperClass W fun k q ↦ (ε k ^ m)⁻¹ * f k q := by
  -- The jets of order `n` for functions of size `ε^(m + n σ)`.
  have key : ∀ n : ℕ, ∀ σ > (0 : ℝ), ∀ (g : K → Lift → ℝ) (b C : ℝ), SeedTaperClass W g →
      (m : ℝ) + n * σ ≤ b → (∀ k, ∀ q ∈ W.dom k, |g k q| ≤ C * ε k ^ b) →
      SeedTaperJets W n fun k q ↦ (ε k ^ m)⁻¹ * g k q := by
    intro n σ hσ
    have hreg (g : K → Lift → ℝ) (hg : SeedTaperClass W g) :
        SeedTaperReg W fun k q ↦ (ε k ^ m)⁻¹ * g k q :=
      ⟨fun k ↦ contDiffOn_const.mul (hg.reg.smooth k), fun k z hz t s ↦
        congrArg (_ * ·) (hg.reg.per₁ k z hz t s), fun k z hz s t ↦
          congrArg (_ * ·) (hg.reg.per₂ k z hz s t)⟩
    have hzero (g : K → Lift → ℝ) (b C : ℝ) (hg : SeedTaperClass W g) (hb : (m : ℝ) ≤ b)
        (hC : ∀ k, ∀ q ∈ W.dom k, |g k q| ≤ C * ε k ^ b) :
        SeedTaperJets W 0 fun k q ↦ (ε k ^ m)⁻¹ * g k q := by
      refine ⟨hreg g hg, |C|, abs_nonneg C, 0, fun k q hq j hj ↦ ?_⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      have hεm := pow_pos (hε k).1 m
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos hεm, inv_mul_le_iff₀ hεm, mul_comm]
      refine (hC k q hq).trans (mul_le_mul (le_abs_self C) ?_ (Real.rpow_nonneg (hε k).1.le _)
        (abs_nonneg C))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (hε k).1 (hε k).2 hb
    induction n with
    | zero =>
      intro g b C hg hb hC
      exact hzero g b C hg (by simpa using hb) hC
    | succ n ih =>
      intro g b C hg hb hC
      rw [Nat.cast_succ, add_mul, one_mul] at hb
      have hn : 0 ≤ (n : ℝ) * σ := by positivity
      refine SeedTaperJets.succ_of_dir (hzero g b C hg (by linarith) hC) fun d ↦ ?_
      obtain ⟨C', hC'⟩ := exists_dir_le hg hε hstar hB hσ hC d
      exact (ih (seedTaperDir d g) (b - σ) C' (hg.dir d) (by linarith) hC').congr fun k q hq ↦
        seedTaperDir_const_mul hg.reg (fun k ↦ (ε k ^ m)⁻¹) d hq
  intro n
  have h₁ : 0 < (b - m) / (n + 1) := div_pos (sub_pos.mpr hm) (by positivity)
  refine key n _ h₁ f b C hf ?_ hC
  have h₂ : (n : ℝ) * ((b - m) / (n + 1)) ≤ b - m := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sub_pos.mpr hm]
  linarith

end NLW
