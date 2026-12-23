module

public import NLW.Acoustic.VanishCloseBandSumGapSymbol

import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Scalar.NarrowGapSymbolJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slowly varying factors of the sums over gaps

Section 8.9, proof of Lemma 8.14: besides the forms and the cutoffs, the test and its slow
derivative contain a cutoff in the position, the magnitude `k`, and the logarithmic rate of `k` at a
fixed radian covector. Their derivatives in the position and the rescaled covector cost powers of
the logarithm of the scale.

* `VanishCloseBandSumFactor.mul`, `VanishCloseBandSumFactor.position`: products and cutoffs.
* `VanishCloseBandSumCoefficients.factor_magnitude`, `.factor_logRate`: the magnitude and its rate.
* `VanishCloseBandSumCoefficients.logRate_eq`: the logarithmic rate of the magnitude as a quotient.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "Raw" => Space × (Fin 3 → ℝ)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

/-- The logarithmic rate of the magnitude at a fixed radian covector. -/
@[expose] def bandSumLogRate
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g) (m : ℕ)
    (p : PT) : ℝ :=
  vanishCloseBandSumTime (S.bandSumMagnitude m) p / S.bandSumMagnitude m p

variable {α : ℝ} {J₀ : ℕ}

private theorem one_le_window (hα : 0 < α) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) :
    1 ≤ 1 + S.bandSumLength α m t :=
  le_add_of_nonneg_right (bandSumLength_inv_lt hα ht).1.le

/-- Products of factors are factors. -/
theorem VanishCloseBandSumFactor.mul (hα : 0 < α) {R R' : ℕ → ℕ → PT → ℝ}
    (hR : S.VanishCloseBandSumFactor α J₀ R) (hR' : S.VanishCloseBandSumFactor α J₀ R') :
    S.VanishCloseBandSumFactor α J₀ (fun m j p ↦ R m j p * R' m j p) := by
  obtain ⟨T, hT, D, hD, e, h⟩ := hR.jets
  obtain ⟨T', hT', D', hD', e', h'⟩ := hR'.jets
  refine ⟨fun m j ↦ (hR.smooth m j).mul (hR'.smooth m j), T * T', mul_pos hT hT', 2 * max D D',
    ?_, e + e', fun m t ht j hj ↦ ?_⟩
  · linarith only [hD, le_max_left D D']
  obtain ⟨r, hr, hrR, hrj⟩ := h m t ht j hj
  obtain ⟨r', hr', hrR', hrj'⟩ := h' m t ht j hj
  have hW := one_le_window hα ht
  have hW₀ := zero_le_one.trans hW
  refine ⟨fun x ↦ r x * r' x, hr.mul hr', fun w ↦ by rw [hrR, hrR'], fun x h₁ h₂ i hi ↦ ?_⟩
  have hM : 0 ≤ max D D' := (zero_le_one.trans hD).trans (le_max_left _ _)
  have hs {E : ℝ} (hE : 0 ≤ E) (hEm : E ≤ max D D') (l : ℕ) :
      (E * (1 + S.bandSumLength α m t)) ^ l ≤ (max D D' * (1 + S.bandSumLength α m t)) ^ l :=
    pow_le_pow_left₀ (mul_nonneg hE hW₀) (mul_le_mul_of_nonneg_right hEm hW₀) l
  have hp := norm_iteratedFDeriv_smul_at_le (f := r) (g := r') (x := x) (r := i)
    (C := T * (1 + S.bandSumLength α m t) ^ e) (D := T' * (1 + S.bandSumLength α m t) ^ e')
    (L := max D D' * (1 + S.bandSumLength α m t))
    (hr.contDiffAt.of_le (by simp)) (hr'.contDiffAt.of_le (by simp)) (by positivity)
    (mul_nonneg hM hW₀)
    (fun l hl ↦ (hrj x h₁ h₂ l (hl.trans hi)).trans (mul_le_mul_of_nonneg_left
      (hs (zero_le_one.trans hD) (le_max_left _ _) l) (by positivity)))
    (fun l hl ↦ (hrj' x h₁ h₂ l (hl.trans hi)).trans (mul_le_mul_of_nonneg_left
      (hs (zero_le_one.trans hD') (le_max_right _ _) l) (by positivity)))
  refine hp.trans_eq ?_
  rw [pow_add]
  ring

/-- A smooth function of the position with compact support is a factor. -/
theorem VanishCloseBandSumFactor.position (hα : 0 < α) {η : Space → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) : S.VanishCloseBandSumFactor α J₀ (fun _ _ p ↦ η p.2.1) := by
  have hb (i : ℕ) : ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ i η y‖ ≤ C :=
    (hη.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hηc.iteratedFDeriv i)
  choose C hC using hb
  let T := 1 + ∑ i ∈ Finset.range 31, |C i|
  have hT : 0 < T := by positivity
  refine ⟨fun _ _ ↦ hη.comp (contDiff_fst.comp contDiff_snd), T, hT, 1, le_rfl, 0,
    fun m t ht j _ ↦ ⟨fun x ↦ η x.1, hη.comp contDiff_fst, fun _ ↦ rfl, fun x _ _ i hi ↦ ?_⟩⟩
  have h₁ : ‖iteratedFDeriv ℝ i (fun x : Raw ↦ η x.1) x‖ ≤ ‖iteratedFDeriv ℝ i η x.1‖ := by
    let L := ContinuousLinearMap.fst ℝ Space (Fin 3 → ℝ)
    have he : (fun x : Raw ↦ η x.1) = η ∘ L := rfl
    rw [he, L.iteratedFDeriv_comp_right (n := ∞) hη x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ Space (Fin 3 → ℝ)))
  rw [pow_zero, mul_one, one_mul]
  refine (h₁.trans (hC i x.1)).trans (le_trans ?_ (le_mul_of_one_le_right hT.le
    (one_le_pow₀ (one_le_window hα ht))))
  have h := Finset.single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left zero_le_one))

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The time derivative of the metric at a fixed time: smooth, with uniform jets through order
thirty. -/
theorem metric_rate_jets (m : ℕ) (t : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y ↦ deriv (fun r ↦ S.metric (S.σ m) i j (r, y)) t) ∧ ∀ r ≤ 30, ∀ y,
      ‖iteratedFDeriv ℝ r (fun y ↦ deriv (fun r ↦ S.metric (S.σ m) i j (r, y)) t) y‖ ≤ D := by
  let f := S.metric (S.σ m) i j
  have hf : ContDiff ℝ ∞ f := hS.metric_smooth m i j
  let e : FT := (1, 0)
  let L : (FT →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have he : ‖e‖ ≤ 1 := by simp [e, Prod.norm_def]
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun A ↦ by
    rw [one_mul]
    exact (A.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hj : ∀ r ≤ 30, ∀ z, ‖iteratedFDeriv ℝ r (fun z ↦ L (fderiv ℝ f z)) z‖ ≤ D := by
    intro r hr z
    have h := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ f) (x := z) (n := r)
      hdf.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (hS.metric_jets_succ m i j (r + 1) (by omega) z))
  have hsl := norm_graph_join_material_slice_jet (f := fun z ↦ L (fderiv ℝ f z))
    (L.contDiff.comp hdf) hj t
  have hfun : (fun y ↦ deriv (fun r ↦ S.metric (S.σ m) i j (r, y)) t) =
      fun y ↦ L (fderiv ℝ f (t, y)) := by
    funext y
    have h₁ := (hf.differentiable (by simp) (t, y)).hasFDerivAt
    have h₂ : HasDerivAt (fun r : ℝ ↦ ((r, y) : FT)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (HasFDerivAt.comp_hasDerivAt t h₁ h₂).deriv
  rw [hfun]
  exact hsl

/-- The magnitude is a factor. -/
theorem factor_magnitude (hα : 0 < α) :
    S.VanishCloseBandSumFactor α J₀ (fun m _ p ↦ S.bandSumMagnitude m p) := by
  obtain ⟨D₁, hD₁, hj⟩ := narrowGapFrequency_jet_le (b := fun p : ℕ × ℝ ↦ S.bandMetric p.1 p.2)
    hS.const_pos hS.elliptic_pos (fun p i j ↦ (hS.contDiff_bandMetric p.1 p.2 i j).of_le (by simp))
    (fun p i j r hr y ↦ hS.metric_slice_jets p.1 p.2 i j r hr y)
    (fun p y z ↦ hS.bandMetric_elliptic p.1 p.2 y z)
  refine ⟨fun m _ ↦ hS.contDiff_magnitude m, 3, by norm_num, D₁, hD₁, 1, fun m t ht j _ ↦ ?_⟩
  have hH := S.bandScale_pos m t
  have hN := (bandSumLength_inv_lt hα ht).1.le
  have hW := one_le_window hα ht
  refine ⟨fun x ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2,
    contDiff_narrowGapFrequency hH (fun i j ↦ hS.contDiff_bandMetric m t i j)
      (fun y z ↦ (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans (hS.bandMetric_elliptic m t y z)),
    fun _ ↦ rfl, fun x h₁ h₂ i hi ↦ ?_⟩
  have hk : narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2 ≤
      3 * (1 + S.bandSumLength α m t) := by
    have hb : 2 * narrowWindowB ≤ 1 := by norm_num [narrowWindowB]
    have := mul_le_mul_of_nonneg_right hb hN
    linarith only [h₂, this]
  rw [pow_one]
  by_cases hi₀ : i = 0
  · subst i
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans h₁)]
    exact hk
  · refine (hj (m, t) _ hH x h₁ i (Nat.one_le_iff_ne_zero.mpr hi₀) hi).trans ?_
    rw [mul_comm]
    refine mul_le_mul hk (pow_le_pow_left₀ (zero_le_one.trans hD₁) (le_mul_of_one_le_right
      (zero_le_one.trans hD₁) hW) i) (by positivity) (by positivity)

/-- The time derivative of the magnitude at a fixed radian covector, and its logarithmic rate as a
quotient of quadratic forms in the rescaled covector. -/
theorem logRate_eq (m : ℕ) (t : ℝ) (w : Space × Space) :
    S.bandSumLogRate m (t, w) = narrowGapQuadraticLogRate (S.bandMetric m t)
      (fun y i j ↦ (1 / 2) * deriv (fun r ↦ S.metric (S.σ m) i j (r, y)) t -
        δ * S.metric (S.σ m) i j (t, y)) δ (S.bandScale m t) w.1
          (WithLp.ofLp (S.bandScale m t • w.2)) := by
  obtain ⟨y, ξ⟩ := w
  let H := S.bandScale m
  have hH := S.bandScale_pos m t
  have hdH (r : ℝ) : HasDerivAt H (-δ * H r) r := by
    have h := ((hasDerivAt_id r).const_mul (-δ)).exp.const_mul (S.k (S.σ m))
    refine h.congr_deriv ?_
    change S.k (S.σ m) * (Real.exp (-δ * r) * (-δ * 1)) = -δ * (S.k (S.σ m) * Real.exp (-δ * r))
    ring
  have hb (i j : Fin 3) : HasDerivAt (fun u ↦ S.metric (S.σ m) i j (u, y))
      (deriv (fun r ↦ S.metric (S.σ m) i j (r, y)) t) t :=
    ((hS.metric_smooth m i j).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) t |>.hasDerivAt
  have hz (i : Fin 3) : HasDerivAt (fun u ↦ WithLp.ofLp (H u • ξ) i)
      (-δ * H t * WithLp.ofLp ξ i) t := (hdH t).mul_const _
  have h := hasDerivAt_narrowGapFrequency_along (H := H)
    (b := fun u i j ↦ S.metric (S.σ m) i j (u, y)) (z := fun u ↦ WithLp.ofLp (H u • ξ)) hH (hdH t) hb hz
    ((mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans (hS.bandMetric_elliptic m t y _))
  have hk : vanishCloseBandSumTime (S.bandSumMagnitude m) (t, y, ξ) =
      deriv (fun r ↦ S.bandSumMagnitude m (r, y, ξ)) t :=
    vanishCloseBandSumTime_eq_deriv (hS.contDiff_magnitude m).contDiffAt
  have hk' : HasDerivAt (fun r ↦ S.bandSumMagnitude m (r, y, ξ)) _ t := h
  have hpos := hS.magnitude_pos m (t, y, ξ)
  let z := WithLp.ofLp (H t • ξ)
  let Q : ℝ := H t ^ 2 + ∑ i, ∑ j, S.metric (S.σ m) i j (t, y) * z i * z j
  have hQ : S.bandSumMagnitude m (t, y, ξ) = √Q := rfl
  have hQ₀ : 0 < Q := Real.sqrt_pos.mp (hQ ▸ hpos)
  rw [bandSumLogRate, hk, hk'.deriv, hQ]
  change (_ / (2 * √Q)) / √Q = _ / Q
  have hsq : 2 * √Q * √Q = Q * 2 := by
    rw [mul_assoc, Real.mul_self_sqrt hQ₀.le, mul_comm]
  rw [div_div, hsq, ← div_div, div_right_comm]
  congr 1
  rw [div_eq_iff two_ne_zero, add_mul, Finset.sum_mul]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzi (l : Fin 3) : WithLp.ofLp (H t • ξ) l = H t * WithLp.ofLp ξ l := rfl
  have hzi' (l : Fin 3) : WithLp.ofLp (S.bandScale m t • ξ) l = H t * WithLp.ofLp ξ l := rfl
  simp only [hzi, hzi']
  ring

/-- The logarithmic rate of the magnitude is a factor. -/
theorem factor_logRate (hα : 0 < α) :
    S.VanishCloseBandSumFactor α J₀ (fun m _ p ↦ S.bandSumLogRate m p) := by
  let T (p : ℕ × ℝ) (y : Space) (i j : Fin 3) : ℝ :=
    (1 / 2) * deriv (fun r ↦ S.metric (S.σ p.1) i j (r, y)) p.2 - δ * S.metric (S.σ p.1) i j (p.2, y)
  have hT (p : ℕ × ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ T p y i j) :=
    (contDiff_const.mul (hS.metric_rate_jets p.1 p.2 i j).1).sub
      (contDiff_const.mul (hS.contDiff_bandMetric p.1 p.2 i j))
  have hδ := hS.damping_pos.le
  have hD := hS.const_pos
  let B := (1 + δ) * D
  have hB : 0 < B := by positivity
  have hDB : D ≤ B := le_mul_of_one_le_left hD.le (le_add_of_nonneg_right hδ)
  have hTB (p : ℕ × ℝ) (i j : Fin 3) (r : ℕ) (hr : r ≤ 30) (y : Space) :
      ‖iteratedFDeriv ℝ r (fun y ↦ T p y i j) y‖ ≤ B := by
    have h₁ := (hS.metric_rate_jets p.1 p.2 i j).1
    have h₂ := hS.contDiff_bandMetric p.1 p.2 i j
    have a₁ := h₁.contDiffAt (x := y) |>.of_le (by simp : (r : ℕ∞ω) ≤ ∞)
    have a₂ := h₂.contDiffAt (x := y) |>.of_le (by simp : (r : ℕ∞ω) ≤ ∞)
    have he : iteratedFDeriv ℝ r (fun y ↦ T p y i j) y =
        (1 / 2 : ℝ) • iteratedFDeriv ℝ r (fun y ↦ deriv (fun r ↦ S.metric (S.σ p.1) i j (r, y)) p.2) y -
          δ • iteratedFDeriv ℝ r (fun y ↦ S.bandMetric p.1 p.2 y i j) y := by
      rw [← iteratedFDeriv_const_smul_apply' (a := (1 / 2 : ℝ)) a₁,
        ← iteratedFDeriv_const_smul_apply' (a := δ) a₂,
        ← iteratedFDeriv_sub_apply (a₁.const_smul _) (a₂.const_smul _)]
      rfl
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ, Real.norm_of_nonneg (by norm_num)]
    have b₁ := (hS.metric_rate_jets p.1 p.2 i j).2 r hr y
    have b₂ := mul_le_mul_of_nonneg_left (hS.metric_slice_jets p.1 p.2 i j r hr y) hδ
    have b₂' : δ * ‖iteratedFDeriv ℝ r (fun y ↦ S.bandMetric p.1 p.2 y i j) y‖ ≤ δ * D := b₂
    have hB' : B = D + δ * D := by simp only [B]; ring
    rw [hB']
    linarith only [b₁, b₂', hD]
  obtain ⟨C, hC, hj⟩ := narrowGapQuadraticLogRate_jet_le
    (b := fun p : ℕ × ℝ ↦ S.bandMetric p.1 p.2) (T := T) hB hS.elliptic_pos
    (fun p i j ↦ (hS.contDiff_bandMetric p.1 p.2 i j).of_le (by simp))
    (fun p i j ↦ (hT p i j).of_le (by simp))
    (fun p i j r hr y ↦ (hS.metric_slice_jets p.1 p.2 i j r hr y).trans hDB) hTB
    (fun p y z ↦ hS.bandMetric_elliptic p.1 p.2 y z) δ
  refine ⟨fun m _ ↦ (contDiff_vanishCloseBandSumTime (hS.contDiff_magnitude m)).div
    (hS.contDiff_magnitude m) fun p ↦ (hS.magnitude_pos m p).ne', C, hC, 1, le_rfl, 0,
    fun m t ht j _ ↦ ?_⟩
  have hH := S.bandScale_pos m t
  refine ⟨fun x ↦ narrowGapQuadraticLogRate (S.bandMetric m t) (T (m, t)) δ (S.bandScale m t) x.1 x.2,
    ?_, fun w ↦ hS.logRate_eq m t w, fun x h₁ _ i hi ↦ ?_⟩
  · have hquad {b : Space → Matrix (Fin 3) (Fin 3) ℝ} (c : ℝ)
        (hb : ∀ i j, ContDiff ℝ ∞ (fun y ↦ b y i j)) :
        ContDiff ℝ ∞ (fun x : Raw ↦ c + ∑ i, ∑ j, b x.1 i j * x.2 i * x.2 j) := by
      refine contDiff_const.add (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
      have hz (l : Fin 3) : ContDiff ℝ ∞ (fun x : Raw ↦ x.2 l) :=
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) l).comp contDiff_snd
      exact (((hb i j).comp contDiff_fst).mul (hz i)).mul (hz j)
    exact (hquad _ (hT (m, t))).div (hquad _ (hS.contDiff_bandMetric m t)) fun x ↦
      (add_pos_of_pos_of_nonneg (pow_pos hH 2) ((mul_nonneg hS.elliptic_pos.le
        (sq_nonneg _)).trans (hS.bandMetric_elliptic m t x.1 x.2))).ne'
  · rw [pow_zero, mul_one, one_mul]
    exact ((hj (m, t) _ hH).2 x h₁ i hi).trans
      (le_mul_of_one_le_right hC.le (one_le_pow₀ (one_le_window hα ht)))

end VanishCloseBandSumCoefficients

end GraphJoinFailureSequence
end NLW
