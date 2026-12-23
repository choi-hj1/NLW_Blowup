module

public import NLW.Scalar.JoinSplit
public import NLW.Scalar.JoinedError

import NLW.Scalar.FieldIntegrability
import NLW.Scalar.JoinOrderGain
import NLW.Scalar.NonproductSource
import NLW.Scalar.SliceMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial brackets of the logarithmic joining multiplier

The comparable-frequency part uses the absolute first moment. Higher full
moments control the noncomparable part after the active levels are delayed.
Both contributions are estimated in the unprojected comparison profile.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket
local notation "B[" A "]" => (fun i ↦ A i - Real.sqrt (A i))
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "L[" h "," δ "," a "]" => Real.log (H[h, δ] a)⁻¹
local notation "f[" γ "," δ "," A "," t "]" => smoothLevelLimit γ (δ / 32) A t
local notation "W[" h "," δ "," γ "," A "," t "," K "," hB "," s "]" =>
  sourcePlusWeight (sourceActiveLevels B[A] hB) K (smoothStageIncrement A t δ)
    (fun a ↦ γ * a) H[h, δ] (s : ℝ)⁻¹
local notation "order[" j "]" => (Bool.rec (motive := fun _ ↦ ℕ) 2 1 j)
local notation "loss[" j "]" => (Bool.rec (motive := fun _ ↦ ℕ) 0 1 j)
local notation "input[" h "," δ "," j "," x "]" =>
  (Bool.rec (motive := fun _ ↦ ℝ) 1 (lam (x : ST).2 + (H[h, δ] x.1)⁻¹)⁻¹ j)

private theorem measurable_join_spatial_comparison {h δ : ℝ} {f : ℝ → ℝ}
    {c u : ST → ℂ} {p : Space → ℂ} (hf : Measurable f)
    (hc : Measurable c) (hu : Measurable u) (hp : Measurable p) :
    Measurable (joinedErrorProfile H[h, δ] f
      (fun x ↦ joinSpatialCommutator h δ x.1 c u p x.2)) := by
  have hH : Measurable H[h, δ] := by unfold sourceScheduleScale; fun_prop
  have hl := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  have hJ : Measurable (fun x : ST ↦ (joinSymbol h δ x : ℂ)) := by
    apply Complex.continuous_ofReal.measurable.comp
    unfold joinSymbol
    exact contDiff_joinCutoff.continuous.measurable.comp
      ((hl.log.div (hH.comp measurable_fst).inv.log).sub_const 4)
  let shift : ST × Space → ST := fun x ↦ (x.1.1, x.1.2 - x.2)
  have hshift : Measurable shift :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have hc' := hc.comp (measurable_fst.fst.prodMk (measurable_snd :
    Measurable (Prod.snd : ST × Space → Space)))
  have hp' := hp.comp hshift.snd
  have hu' := hu.comp hshift
  have hg : Measurable (fun x : ST ↦ joinSpatialCommutator h δ x.1 c u p x.2) :=
    (hc'.mul (hp'.mul ((hJ.comp hshift).mul hu'))).stronglyMeasurable.integral_prod_right'.measurable.sub
      (hJ.mul (hc'.mul (hp'.mul hu')).stronglyMeasurable.integral_prod_right'.measurable)
  have hHa := hH.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
  have hd : Measurable (fun x : ST ↦ d4 (H[h, δ] x.1) (lam x.2)) := by
    unfold d4
    exact measurable_const.add (((hHa.pow_const (5 : ℕ)).mul hl).pow_const (4 : ℕ))
  exact (hHa.inv.log.pow_const (1 / 4 : ℝ)).smul
    (((hf.comp measurable_fst).exp.mul (hl.inv.mul hd)).smul hg)

private theorem memLp_lpNorm_le_of_ae_norm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : α → E} {v : α → F} (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) :
    MemLp u 2 μ ∧ lpNorm u 2 μ ≤ lpNorm v 2 μ :=
  ⟨hv.of_le hu h, ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hu h)⟩

private noncomputable def joinNearConstant : ℝ :=
  Classical.choose exists_joinNearShift_weighted_slice_bound

private theorem temporal_slice_baseline_le {h δ γ s a : ℝ} {A t K : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B[A] atTop atTop)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hH : 0 < H[h, δ] a) (hH₁ : H[h, δ] a ≤ 1)
    (j : Bool) {u : ST → ℂ} (hus : AEStronglyMeasurable (fun η ↦ u (a, η)) volume)
    (hg : MemLp (fun η ↦ (W[h, δ, γ, A, t, K, hB, s] (a, η) *
      input[h, δ, j, (a, η)]) • u (a, η)) 2 volume) :
    let U := fun η ↦ lam η ^ (-(loss[j] : ℤ)) • u (a, η)
    let T := Real.exp (γ * a) * H[h, δ] a ^ loss[j]
    MemLp U 2 volume ∧ T * lpNorm U 2 volume ≤
      2 * lpNorm (fun η ↦ (W[h, δ, γ, A, t, K, hB, s] (a, η) *
        input[h, δ, j, (a, η)]) • u (a, η)) 2 volume := by
  intro U T
  let H := H[h, δ] a
  let W (η : Space) := W[h, δ, γ, A, t, K, hB, s] (a, η)
  let g := fun η ↦ (W η * input[h, δ, j, (a, η)]) • u (a, η)
  have hW : ∀ η, Real.exp (γ * a) ≤ W η := by
    intro η
    rw [show W η = W[h, δ, γ, A, t, K, hB, s] (a, η) from rfl,
      sourcePlusWeight, thresholdWeightPlus, thresholdWeight, Real.exp_le_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha).1)
  have hl : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hT : 0 < T := mul_pos (Real.exp_pos _) (pow_pos hH _)
  have hUmeas : AEStronglyMeasurable U volume :=
    (hl.pow_const (-(loss[j] : ℤ))).aestronglyMeasurable.smul hus
  have hUcmp : ∀ η, ‖(T • U) η‖ ≤ ‖((2 : ℝ) • g : Space → ℂ) η‖ := by
    intro η
    have hη := japaneseBracket_pos η
    have hw₀ := (Real.exp_pos (γ * a)).le.trans (hW η)
    have hi : 0 ≤ (lam η + (H[h, δ] a)⁻¹)⁻¹ := inv_nonneg.mpr (add_nonneg hη.le (inv_nonneg.mpr hH.le))
    cases j
    · simp only [T, U, g, Pi.smul_apply, pow_zero, mul_one, Nat.cast_zero,
        neg_zero, zpow_zero, one_smul, norm_smul, Real.norm_of_nonneg hw₀,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ W η * ‖u (a, η)‖ := mul_le_mul_of_nonneg_right (hW η) (norm_nonneg _)
        _ ≤ 2 * (W η * ‖u (a, η)‖) :=
          le_mul_of_one_le_left (mul_nonneg hw₀ (norm_nonneg _)) (by norm_num)
    · simp only [T, U, g, Pi.smul_apply, pow_one, Nat.cast_one, zpow_neg_one,
        norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hH.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hη.le), Real.norm_of_nonneg (mul_nonneg hw₀ hi),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      change Real.exp (γ * a) * H * ((lam η)⁻¹ * ‖u (a, η)‖) ≤
        2 * (W η * (lam η + H⁻¹)⁻¹ * ‖u (a, η)‖)
      calc
        _ = Real.exp (γ * a) * (H * (lam η)⁻¹) * ‖u (a, η)‖ := by ring
        _ ≤ W η * (2 * (lam η + H⁻¹)⁻¹) * ‖u (a, η)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hW η) (joinFar_baseline_temporal_weight_le hH hH₁ η)
              (mul_nonneg hH.le (inv_nonneg.mpr hη.le)) hw₀) (norm_nonneg _)
        _ = _ := by ring
  obtain ⟨hTU, hTUn⟩ := memLp_lpNorm_le_of_ae_norm_le (hUmeas.const_smul T)
    (hg.const_smul (2 : ℝ)) (.of_forall hUcmp)
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm,
    Real.norm_of_nonneg hT.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hTUn
  have hU : MemLp U 2 volume := by
    convert hTU.const_smul T⁻¹ using 1
    funext η
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
  exact ⟨hU, hTUn⟩

private theorem memLp_join_bracket_slice {h δ γ s a M : ℝ} {A t K : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B[A] atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B[A] i)
    (ha : 0 ≤ a) (hL : 1 ≤ L[h, δ, a]) (hsH : s ≤ (H[h, δ] a)⁻¹)
    (j : Bool) {c u : ST → ℂ} {p : Space → ℂ}
    (hc : Measurable c) (hu : Measurable u) (hp : Measurable p)
    (ho : ∀ ξ, ‖p ξ‖ ≤ lam ξ ^ order[j])
    (hm : Integrable (fun z ↦ ‖z‖ * ‖c (a, z)‖))
    (hmM : (∫ z, ‖z‖ * ‖c (a, z)‖) ≤ M)
    (hm₂ : Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c (a, z)‖))
    (hm₅ : Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c (a, z)‖))
    (htail : H[h, δ] a ^ (-(((sourceActiveLevels B[A] hB a).card : ℝ) / 32)) *
      joinFarMoment (H[h, δ] a) 5 (fun z ↦ c (a, z)) ≤ H[h, δ] a ^ (loss[j] + 2)) :
    let g := fun η ↦ (W[h, δ, γ, A, t, K, hB, s] (a, η) * input[h, δ, j, (a, η)]) • u (a, η)
    let v := fun ξ ↦ joinedErrorProfile H[h, δ] f[γ, δ, A, t]
      (fun x ↦ joinSpatialCommutator h δ x.1 c u p x.2) (a, ξ)
    MemLp g 2 volume → MemLp v 2 volume ∧
      lpNorm v 2 volume ≤ ((joinNearConstant * M + 128) * L[h, δ, a] ^ (-(3 / 4) : ℝ)) * lpNorm g 2 volume := by
  intro g v hg
  let H := H[h, δ] a
  let L := L[h, δ, a]
  let f := f[γ, δ, A, t] a
  let W (η : Space) := W[h, δ, γ, A, t, K, hB, s] (a, η)
  let r := fun (_ : ℝ) (_ : Space) (η : Space) ↦ p η
  let n : ST → ℂ := fun x ↦ backwardFourierShift volume (fun z ↦ c (x.1, z))
    (joinNearShift h δ x.1 p) (fun η ↦ u (x.1, η)) x.2
  let b := joinFarCommutator h δ c u r
  let J (q : ST → ℂ) (ξ : Space) := joinedErrorProfile H[h, δ] f[γ, δ, A, t] q (a, ξ)
  have hcs : AEStronglyMeasurable (fun z ↦ c (a, z)) volume := (hc.comp (measurable_const.prodMk measurable_id : Measurable (fun z : Space ↦ (a, z)))).aestronglyMeasurable
  have hus : AEStronglyMeasurable (fun z ↦ u (a, z)) volume := (hu.comp (measurable_const.prodMk measurable_id : Measurable (fun z : Space ↦ (a, z)))).aestronglyMeasurable
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hH₁ : H ≤ 1 := ((one_lt_inv₀ hH).1 (Real.log_pos_iff (inv_nonneg.mpr hH.le) |>.1 hL₀)).le
  have hl : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hnb : MemLp (J n) 2 volume ∧ lpNorm (J n) 2 volume ≤
      (joinNearConstant * L ^ (-(3 / 4) : ℝ) * (∫ z, ‖z‖ * ‖c (a, z)‖)) * lpNorm g 2 volume := by
    have heq : J n = fun ξ ↦ sourceTimeWeight H[h, δ] a •
        (Real.exp f * d4 H (lam ξ)) • (lam ξ)⁻¹ • n (a, ξ) := by
      funext ξ
      simp only [J, joinedErrorProfile, smul_smul, H, f]
      congr 1
      ring
    rw [heq]
    exact @And.right _ _ (Classical.choose_spec exists_joinNearShift_weighted_slice_bound)
      h δ γ s A t K ht hA hB hh hh₁ hδ hs hdelay a ha hL hsH j
      p (fun z ↦ c (a, z)) (fun η ↦ u (a, η)) hp hcs hus ho hm hg
  let U (η : Space) := lam η ^ (-(loss[j] : ℤ)) • u (a, η)
  let T := Real.exp (γ * a) * H ^ loss[j]
  have hT : 0 < T := mul_pos (Real.exp_pos _) (pow_pos hH _)
  obtain ⟨hU, hTUn⟩ := temporal_slice_baseline_le (h := h) (δ := δ) (γ := γ)
    (s := s) (K := K) ht hA hB hδ.le ha hH hH₁ j hus hg
  have hweak : MemLp (fun η ↦ (lam η ^ loss[j])⁻¹ • u (a, η)) 2 volume := by
    simpa only [U, zpow_neg, zpow_natCast] using hU
  have horder (ξ η : Space) : ‖r a ξ η‖ ≤ (1 : ℝ) * max (lam ξ) (lam η) ^ order[j] :=
    (ho η).trans (by rw [one_mul]; exact pow_le_pow_left₀ (japaneseBracket_pos η).le (le_max_right _ _) _)
  have hmoment : Integrable (fun z ↦ lam z ^ (3 + order[j] + loss[j]) * ‖c (a, z)‖) := by
    cases j <;> exact hm₅
  have hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2) := hp.comp measurable_snd
  have hbc := memLp_joinFarCommutator_slice hh hL₀ zero_le_one hc hu hr loss[j] 3 order[j]
    horder hmoment hU
  have hdegree : 3 + order[j] + loss[j] = 5 := by cases j <;> rfl
  simp only [hdegree] at hbc
  have hJb : AEStronglyMeasurable (J b) volume := by
    have hd : Measurable (fun ξ : Space ↦ d4 H (lam ξ)) := by
      unfold d4
      exact measurable_const.add ((hl.const_mul (H ^ 5)).pow_const (4 : ℕ))
    change AEStronglyMeasurable (fun ξ ↦ sourceTimeWeight H[h, δ] a •
      (Real.exp f * ((lam ξ)⁻¹ * d4 H (lam ξ))) • b (a, ξ)) volume
    have hb : Measurable (fun ξ : Space ↦ b (a, ξ)) :=
      (measurable_joinFarCommutator (h := h) (δ := δ) hc hu hr).comp
        (measurable_const.prodMk measurable_id)
    exact ((((measurable_const (a := Real.exp f)).mul (hl.inv.mul hd)).smul hb).const_smul
      (sourceTimeWeight H[h, δ] a)).aestronglyMeasurable
  let S := sourceTimeWeight H[h, δ] a * Real.exp f
  have hS : 0 ≤ S := mul_nonneg (Real.rpow_nonneg hL₀.le _) (Real.exp_nonneg _)
  let Q (ξ : Space) := lam ξ ^ (3 : ℕ) • b (a, ξ)
  have hdom : ∀ ξ, ‖J b ξ‖ ≤ ‖((2 * S) • Q) ξ‖ := by
    intro ξ
    have hx := japaneseBracket_pos ξ
    have h₃ := pow_nonneg hx.le 3
    have hi := inv_nonneg.mpr hx.le
    have hscale := pow_nonneg hH.le 20
    have heq : (lam ξ)⁻¹ * d4 H (lam ξ) = (lam ξ)⁻¹ + H ^ 20 * lam ξ ^ 3 := by
      unfold d4
      field_simp [hx.ne']
    have hbound : (lam ξ)⁻¹ + H ^ 20 * lam ξ ^ 3 ≤ 2 * lam ξ ^ 3 := by
      rw [two_mul]
      exact add_le_add
        (((inv_le_one₀ hx).2 (one_le_japaneseBracket ξ)).trans (one_le_pow₀ (one_le_japaneseBracket ξ)))
        (mul_le_of_le_one_left h₃ (pow_le_one₀ hH.le hH₁))
    change ‖sourceTimeWeight H[h, δ] a •
      (Real.exp f * ((lam ξ)⁻¹ * d4 H (lam ξ))) • b (a, ξ)‖ ≤
      ‖(2 * S) • (lam ξ ^ (3 : ℕ) • b (a, ξ))‖
    rw [heq]
    simp only [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg f)
      (add_nonneg hi (mul_nonneg hscale h₃))), Real.norm_of_nonneg
      (show 0 ≤ sourceTimeWeight H[h, δ] a from Real.rpow_nonneg hL₀.le _),
      Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS), Real.norm_of_nonneg h₃]
    calc
      _ = S * ((lam ξ)⁻¹ + H ^ 20 * lam ξ ^ 3) * ‖b (a, ξ)‖ := by dsimp only [S]; ring
      _ ≤ _ := by
        calc
          _ ≤ (S * (2 * lam ξ ^ 3)) * ‖b (a, ξ)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hS) (norm_nonneg _)
          _ = _ := by ring
  obtain ⟨hbf, hbfn⟩ := memLp_lpNorm_le_of_ae_norm_le hJb
    ((show MemLp Q 2 volume from hbc.1).const_smul (2 * S)) (.of_forall hdom)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS)] at hbfn
  let N := (sourceActiveLevels B[A] hB a).card
  let m := joinFarMoment H 5 (fun z ↦ c (a, z))
  have hm₀ : 0 ≤ m := integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  have hexp : Real.exp f ≤ Real.exp (γ * a) * H ^ (-((N : ℝ) / 32)) := by
    dsimp only [f, N]
    rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
    exact exp_sourceFullExponent_le_join_active_count (H := H[h, δ]) (F₀ := fun a ↦ γ * a)
      (levels := sourceActiveLevels B[A] hB) (Δ := smoothStageIncrement A t δ) (a := a)
      hH (fun i _ ↦
      (smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ.le ha).2.2)
  have hlogscale : L ^ (1 / 4 : ℝ) * H ^ 2 ≤ L ^ (-(3 / 4) : ℝ) := by
    have hLH : L ≤ H⁻¹ := by linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr hH)]
    have hLH' : L * H ≤ 1 := by
      rw [← inv_mul_cancel₀ hH.ne']
      exact mul_le_mul_of_nonneg_right hLH hH.le
    have hLH₂ : L * H ^ 2 ≤ 1 := by
      rw [pow_two, ← mul_assoc]
      exact (mul_le_of_le_one_left hH.le hLH').trans hH₁
    rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hL₀, Real.rpow_one]
    rw [le_div_iff₀ hL₀, mul_right_comm, mul_assoc]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hL₀.le _) hLH₂
  have hSm : S * m ≤ L ^ (-(3 / 4) : ℝ) * T := by
    change (L ^ (1 / 4 : ℝ) * Real.exp f) * m ≤ _
    calc
      _ ≤ (L ^ (1 / 4 : ℝ) * (Real.exp (γ * a) * H ^ (-((N : ℝ) / 32)))) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hL₀.le _)) hm₀
      _ = (L ^ (1 / 4 : ℝ) * Real.exp (γ * a)) * (H ^ (-((N : ℝ) / 32)) * m) := by ring
      _ ≤ (L ^ (1 / 4 : ℝ) * Real.exp (γ * a)) * H ^ (loss[j] + 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (L ^ (1 / 4 : ℝ) * H ^ 2) * T := by rw [pow_add]; dsimp only [T]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlogscale hT.le
  have hfarBound : lpNorm (J b) 2 volume ≤ (128 * L ^ (-(3 / 4) : ℝ)) * lpNorm g 2 volume := by
    calc
      _ ≤ (2 * S) * ((1 * 2 ^ (5 : ℕ) * m) * lpNorm U 2 volume) :=
        hbfn.trans (mul_le_mul_of_nonneg_left hbc.2 (by positivity))
      _ = (64 : ℝ) * (S * m) * lpNorm U 2 volume := by ring
      _ ≤ (64 : ℝ) * (L ^ (-(3 / 4) : ℝ) * T) * lpNorm U 2 volume := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSm (by norm_num)) lpNorm_nonneg
      _ = (64 * L ^ (-(3 / 4) : ℝ)) * (T * lpNorm U 2 volume) := by ring
      _ ≤ (64 * L ^ (-(3 / 4) : ℝ)) * (2 * lpNorm g 2 volume) :=
        mul_le_mul_of_nonneg_left hTUn (by positivity)
      _ = _ := by ring
  have hsum : v =ᵐ[volume] J n + J b := by
    have hs' : order[j] + loss[j] = 2 := by cases j <;> rfl
    have hsplitMoment : Integrable (fun z ↦ lam z ^ (order[j] + loss[j]) * ‖c (a, z)‖) := by
      rw [hs']
      exact hm₂
    have hsplit := ae_join_spatial_commutator_split (h := h) (δ := δ)
      (d := order[j]) (s := loss[j]) zero_le_one hp hcs
      (fun η ↦ by simpa only [one_mul] using ho η) hsplitMoment hweak
    filter_upwards [hsplit] with ξ hξ
    simp only [v, J, joinedErrorProfile, Pi.add_apply, hξ, smul_add, n, b, r]
  refine ⟨MemLp.ae_eq hsum.symm (hnb.1.add hbf), ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hsum, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (J n) 2 volume + lpNorm (J b) 2 volume := lpNorm_add_le hnb.1 (by norm_num)
    _ ≤ (joinNearConstant * L ^ (-(3 / 4) : ℝ) * M) * lpNorm g 2 volume +
        (128 * L ^ (-(3 / 4) : ℝ)) * lpNorm g 2 volume :=
      add_le_add (hnb.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmM (mul_nonneg (Classical.choose_spec exists_joinNearShift_weighted_slice_bound).1
          (Real.rpow_nonneg hL₀.le _))) lpNorm_nonneg)) hfarBound
    _ = _ := by ring

private theorem memLp_join_bracket_term {h δ γ s aStar M : ℝ} {A t K : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B[A] atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B[A] i)
    (hStar : 0 ≤ aStar ∧ 1 ≤ L[h, δ, aStar] ∧ s ≤ (H[h, δ] aStar)⁻¹)
    (hM : 0 ≤ M) (j : Bool) {c u : ST → ℂ} {p : Space → ℂ}
    (hc : Measurable c) (hu : Measurable u) (hp : Measurable p)
    (ho : ∀ ξ, ‖p ξ‖ ≤ lam ξ ^ order[j])
    (hm : ∀ᵐ a ∂volume.restrict (Ioi aStar),
      Integrable (fun z ↦ ‖z‖ * ‖c (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c (a, z)‖) ≤ M)
    (hmom : ∀ n : ℕ, ∀ᵐ a ∂volume.restrict (Ioi aStar),
      Integrable (fun z ↦ lam z ^ n * ‖c (a, z)‖))
    (htail : ∀ᵐ a ∂volume.restrict (Ioi aStar),
      H[h, δ] a ^ (-(((sourceActiveLevels B[A] hB a).card : ℝ) / 32)) *
      joinFarMoment (H[h, δ] a) 5 (fun z ↦ c (a, z)) ≤ H[h, δ] a ^ 3) :
    let μ := (volume.restrict (Ioi aStar)).prod (volume : Measure Space)
    let g := fun x ↦ (W[h, δ, γ, A, t, K, hB, s] x * input[h, δ, j, x]) • u x
    let v := joinedErrorProfile H[h, δ] f[γ, δ, A, t]
      (fun x ↦ joinSpatialCommutator h δ x.1 c u p x.2)
    MemLp g 2 μ → MemLp v 2 μ ∧
      lpNorm v 2 μ ≤ ((joinNearConstant * M + 128) * L[h, δ, aStar] ^ (-(3 / 4) : ℝ)) *
        lpNorm g 2 μ := by
  intro μ g v hg
  have hf : Measurable f[γ, δ, A, t] := by
    rw [← funext (sourceFullExponent_eq_smoothLevelLimit ht hB γ δ)]
    exact measurable_sourceFullExponent _ (measurable_smoothStageIncrement_active ht hB δ)
      (measurable_const.mul measurable_id)
  have hvm := measurable_join_spatial_comparison (h := h) (δ := δ) hf hc hu hp
  have hW : Measurable W[h, δ, γ, A, t, K, hB, s] := by
    change Measurable (fun x ↦ W[h, δ, γ, A, t, K, hB, s] x)
    simpa only [sourcePlusWeight, thresholdWeightPlus, inv_inv] using
      (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s).1
  have hHm : Measurable H[h, δ] := by unfold sourceScheduleScale; fun_prop
  have hi : Measurable (fun x : ST ↦ input[h, δ, j, x]) := by
    cases j
    · exact measurable_const
    · exact ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).add
        (hHm.comp measurable_fst).inv).inv
  have hgm : Measurable g := (hW.mul hi).smul hu
  obtain ⟨hgs, hgt, hgn⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hgm hg
  let cost := (joinNearConstant * M + 128) * L[h, δ, aStar] ^ (-(3 / 4) : ℝ)
  have hC : 0 ≤ joinNearConstant := (Classical.choose_spec exists_joinNearShift_weighted_slice_bound).1
  have hbase := zero_le_one.trans hStar.2.1
  have hcost : 0 ≤ cost :=
    mul_nonneg (add_nonneg (mul_nonneg hC hM) (by norm_num)) (Real.rpow_nonneg hbase _)
  have hslice : ∀ᵐ a ∂volume.restrict (Ioi aStar), MemLp (fun ξ ↦ v (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ v (a, ξ)) 2 volume ≤ cost * lpNorm (fun ξ ↦ g (a, ξ)) 2 volume := by
    filter_upwards [hgs, hm, hmom 2, hmom 5, htail, ae_restrict_mem measurableSet_Ioi]
      with a hg' hm' hm₂ hm₅ htail' ha
    have hlog : L[h, δ, aStar] ≤ L[h, δ, a] := by
      simp only [log_inv_sourceScheduleScale hh]
      exact add_le_add_left (mul_le_mul_of_nonneg_left ha.le hδ.le) _
    have hLa := hStar.2.1.trans hlog
    have hHpos : 0 < H[h, δ] a := mul_pos hh (Real.exp_pos _)
    have hH₁ : H[h, δ] a ≤ 1 := ((one_lt_inv₀ hHpos).1
      ((Real.log_pos_iff (inv_nonneg.mpr hHpos.le)).1 (zero_lt_one.trans_le hLa))).le
    have hsa : s ≤ (H[h, δ] a)⁻¹ := by
      refine hStar.2.2.trans (inv_anti₀ hHpos ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ.le))) hh.le
    have hpowers : H[h, δ] a ^ (3 : ℕ) ≤ H[h, δ] a ^ (loss[j] + 2) :=
      pow_le_pow_of_le_one hHpos.le hH₁ (by cases j <;> decide)
    have hb := memLp_join_bracket_slice (h := h) (δ := δ) (γ := γ) (s := s)
      (K := K) ht hA hB hh hh₁ hδ hs hdelay (hStar.1.trans ha.le) hLa hsa
      j hc hu hp ho hm'.1 hm'.2 hm₂ hm₅ (htail'.trans hpowers) hg'
    refine ⟨hb.1, hb.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hStar.2.1) hlog (by norm_num))
      (add_nonneg (mul_nonneg hC hM) (by norm_num))) lpNorm_nonneg
  let gn := fun a ↦ lpNorm (fun ξ ↦ g (a, ξ)) 2 (volume : Measure Space)
  let vn := fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 (volume : Measure Space)
  have hcmp : ∀ᵐ a ∂volume.restrict (Ioi aStar), ‖vn a‖ ≤ ‖(cost • gn) a‖ :=
    hslice.mono fun a hx ↦ by
      simpa only [vn, gn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hcost,
        Real.norm_of_nonneg lpNorm_nonneg] using hx.2
  obtain ⟨hvt, hvtn⟩ := memLp_lpNorm_le_of_ae_norm_le
    (measurable_lpNorm_slice (f := fun a ξ ↦ v (a, ξ)) hvm 2).aestronglyMeasurable
    (hgt.const_smul cost) hcmp
  obtain ⟨hv, hvn⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hvm (hslice.mono fun _ hx ↦ hx.1) hvt
  refine ⟨hv, ?_⟩
  rw [hvn, ← hgn]
  simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hcost] using hvtn

local notation "T₁Index" => Option (Fin 3)
local notation "T₂Index" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))

/-- Fourier symbol of a multiplication term or coordinate derivative in the
first spatial operator. The multiplication term is indexed by `none`. -/
@[expose] noncomputable def joinT1Symbol (i : T₁Index) (η : Space) : ℂ :=
  i.elim 1 (fun k ↦ Complex.I * (η k : ℂ))

/-- Fourier symbol of a multiplication term, coordinate derivative, or
ordered pair of coordinate derivatives in the second spatial operator. -/
@[expose] noncomputable def joinT2Symbol (i : T₂Index) (η : Space) : ℂ :=
  i.elim 1 (fun k ↦ k.elim (fun l ↦ joinT1Symbol (some l) η)
    (fun l ↦ joinT1Symbol (some l.1) η * joinT1Symbol (some l.2) η))

/-- Fourier field of the spatial brackets with the main joining multiplier.
The coefficients are the normalized Fourier densities of the spatially
varying parts. Both operators allow multiplication terms, including the
spatially varying zeroth-order term in the second operator. A spatially
constant coefficient commutes with the multiplier. -/
@[expose] noncomputable def joinT1T2Bracket (h δ : ℝ)
    (c₁ : T₁Index → ST → ℂ) (c₂ : T₂Index → ST → ℂ)
    (wₐ w : ST → ℂ) (x : ST) : ℂ :=
  (∑ i, joinSpatialCommutator h δ x.1 (c₁ i) wₐ (joinT1Symbol i) x.2) +
    ∑ i, joinSpatialCommutator h δ x.1 (c₂ i) w (joinT2Symbol i) x.2

private theorem measurable_norm_joinT1Symbol (i : T₁Index) :
    Measurable (joinT1Symbol i) ∧ ∀ ξ, ‖joinT1Symbol i ξ‖ ≤ lam ξ ^ (1 : ℕ) := by
  cases i with
  | none =>
    exact ⟨measurable_const, fun ξ ↦ by
      simpa only [joinT1Symbol, Option.elim_none, norm_one, pow_one] using one_le_japaneseBracket ξ⟩
  | some i =>
    exact ⟨(measurable_join_spatial_derivative_symbols i i).1, fun ξ ↦ by
      simpa only [joinT1Symbol, Option.elim_some, pow_one] using (norm_join_spatial_derivative_symbols_le ξ i i).1⟩

private theorem measurable_norm_joinT2Symbol (i : T₂Index) :
    Measurable (joinT2Symbol i) ∧ ∀ ξ, ‖joinT2Symbol i ξ‖ ≤ lam ξ ^ (2 : ℕ) := by
  rcases i with _ | (i | i)
  · exact ⟨measurable_const, fun ξ ↦ by
      simpa only [joinT2Symbol, Option.elim_none, norm_one] using
        (one_le_pow₀ (one_le_japaneseBracket ξ) : 1 ≤ lam ξ ^ (2 : ℕ))⟩
  · exact ⟨(measurable_join_spatial_derivative_symbols i i).1, fun ξ ↦
      (norm_join_spatial_derivative_symbols_le ξ i i).1.trans (by simpa only [pow_one] using
        (pow_le_pow_right₀ (one_le_japaneseBracket ξ) (by decide : (1 : ℕ) ≤ 2)))⟩
  · exact ⟨(measurable_join_spatial_derivative_symbols i.1 i.2).2,
      fun ξ ↦ (norm_join_spatial_derivative_symbols_le ξ i.1 i.2).2⟩

private theorem memLp_join_profile_sum {ι : Type*} (I : Finset ι)
    {μ : Measure ST} {H f : ℝ → ℝ} {F : ι → ST → ℂ} {b : ℝ}
    (hf : ∀ i ∈ I, MemLp (joinedErrorProfile H f (F i)) 2 μ ∧
      lpNorm (joinedErrorProfile H f (F i)) 2 μ ≤ b) :
    MemLp (joinedErrorProfile H f (fun x ↦ ∑ i ∈ I, F i x)) 2 μ ∧
      lpNorm (joinedErrorProfile H f (fun x ↦ ∑ i ∈ I, F i x)) 2 μ ≤ (I.card : ℝ) * b := by
  have heq : joinedErrorProfile H f (fun x ↦ ∑ i ∈ I, F i x) =
      ∑ i ∈ I, joinedErrorProfile H f (F i) := by
    funext x
    simp only [joinedErrorProfile, Finset.sum_apply, Finset.smul_sum]
  rw [heq]
  have hm i hi := (hf i hi).1
  refine ⟨memLp_finsetSum' I hm, (lpNorm_sum_le hm (by norm_num)).trans ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun i hi ↦ (hf i hi).2)

private noncomputable def joinBracketScaleThreshold (C : ℕ → ℝ) (i : ℕ) : ℝ :=
  (max 1 ((2 : ℝ) ^ (i + 3) * C (5 + (i + 3))))⁻¹

private theorem joinBracketScaleThreshold_mem (C : ℕ → ℝ) (i : ℕ) :
    joinBracketScaleThreshold C i ∈ Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)),
    (inv_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_left _ _)⟩

private theorem joinFarMoment_le_cube_of_full_moment {H : ℝ} (hH : 0 < H)
    {c : Space → ℂ} {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n) (i : ℕ)
    (hsmall : H ≤ joinBracketScaleThreshold C i)
    (hm : Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c z‖))
    (hmn : Integrable (fun z ↦ lam z ^ (5 + (i + 3)) * ‖c z‖))
    (hbound : (∫ z, lam z ^ (5 + (i + 3)) * ‖c z‖) ≤
      C (5 + (i + 3)) * H ^ (-((((5 + (i + 3)) + 5 : ℕ) : ℝ) / 2))) :
    H ^ (-((i : ℝ) / 32)) * joinFarMoment H 5 c ≤ H ^ 3 := by
  let n := i + 3
  let D := (2 : ℝ) ^ n * C (5 + n)
  let E : ℝ := 4 * (n : ℝ) - (((5 + n) + 5 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - 3
  have hE : 1 ≤ E := by
    dsimp only [E, n]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hD : 0 ≤ D := mul_nonneg (by positivity) (hC _)
  have hH₁ : H ≤ 1 := hsmall.trans (joinBracketScaleThreshold_mem C i).2
  have hpay : D * H ^ E ≤ 1 := by
    calc
      _ ≤ D * H := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hH.le hH₁ hE) hD
      _ ≤ max 1 D * H := mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le
      _ ≤ max 1 D * (max 1 D)⁻¹ :=
        mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans (le_max_left _ _))
      _ = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hgain := joinFarMoment_le (n := n) hH hm hmn
  calc
    _ ≤ H ^ (-((i : ℝ) / 32)) * ((2 * H ^ 4) ^ n *
        (C (5 + n) * H ^ (-((((5 + n) + 5 : ℕ) : ℝ) / 2)))) :=
      mul_le_mul_of_nonneg_left (hgain.trans (mul_le_mul_of_nonneg_left hbound (by positivity)))
        (Real.rpow_nonneg hH.le _)
    _ = (D * H ^ E) * H ^ (3 : ℕ) := by
      dsimp only [D, E]
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast H (4 * n),
        Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast H 3]
      rw [show 4 * (n : ℝ) - ↑(5 + n + 5) / 2 - ↑i / 32 - 3 =
        (-(↑i / 32) + 4 * (n : ℝ) + -(↑(5 + n + 5) / 2)) - (3 : ℕ) by push_cast; ring,
        Real.rpow_sub hH, Real.rpow_add hH, Real.rpow_add hH]
      field_simp [(Real.rpow_pos_of_pos hH (3 : ℝ)).ne']
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpay (pow_nonneg hH.le 3)

/-- The actual sum `[T₁,pₛ]wₐ + [T₂,pₛ]w` gains `L(aStar)^(-3/4)` in
the full comparison profile before multiplication by the output cutoff.
The coefficient assumptions are the bounded first absolute Fourier moment
and the full higher moments on the physical frequency scale. The stage
threshold is chosen from these moments before choosing the temporal
inputs. The only input norms are the two scheduled temporal norms. -/
theorem exists_joinT1T2_bracket_estimate {h δ s M a₀ : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s) (hM : 0 ≤ M)
    (c₁ : T₁Index → ST → ℂ) (c₂ : T₂Index → ST → ℂ)
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (hm₁ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀), Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧
      (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M)
    (hm₂ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀), Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧
      (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M)
    (hfull₁ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀), Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (hfull₂ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀), Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ aStar in atTop,
      ∀ (A t K : ℕ → ℝ) (γ : ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto B[A] atTop atTop),
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B[A] i) →
      (∀ᵐ a ∂volume.restrict (Ioi aStar), H[h, δ] a ≤ ε ((sourceActiveLevels B[A] hB a).card)) →
      ∀ {wₐ w : ST → ℂ}, Measurable wₐ → Measurable w →
      let μ := (volume.restrict (Ioi aStar)).prod (volume : Measure Space)
      let g₁ := fun x : ST ↦ (W[h, δ, γ, A, t, K, hB, s] x *
        (lam x.2 + (H[h, δ] x.1)⁻¹)⁻¹) • wₐ x
      let g₂ := fun x : ST ↦ W[h, δ, γ, A, t, K, hB, s] x • w x
      let v := joinedErrorProfile H[h, δ] f[γ, δ, A, t] (joinT1T2Bracket h δ c₁ c₂ wₐ w)
      MemLp g₁ 2 μ → MemLp g₂ 2 μ → MemLp v 2 μ ∧ lpNorm v 2 μ ≤
        (D * L[h, δ, aStar] ^ (-(3 / 4) : ℝ)) * (lpNorm g₁ 2 μ + lpNorm g₂ 2 μ) := by
  classical
  let ι := T₁Index ⊕ T₂Index
  let c : ι → ST → ℂ := Sum.elim c₁ c₂
  have hm (i : ι) := Sum.rec (motive := fun i ↦ ∀ n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
    Integrable (fun z ↦ lam z ^ n * ‖c i (a, z)‖) ∧
    (∫ z, lam z ^ n * ‖c i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    hfull₁ hfull₂ i
  let ε := joinBracketScaleThreshold C
  let D₀ := joinNearConstant * M + 128
  have hD₀ : 0 ≤ D₀ := add_nonneg
    (mul_nonneg (Classical.choose_spec exists_joinNearShift_weighted_slice_bound).1 hM) (by norm_num)
  refine ⟨ε, joinBracketScaleThreshold_mem C,
    13 * D₀, mul_nonneg (by norm_num) hD₀, ?_⟩
  filter_upwards [eventually_join_order_gain_tail hh hδ hs, eventually_ge_atTop a₀]
    with aStar hStar hlate
  intro A t K γ ht hA hB hdelay hsmall wₐ w hwₐ hw μ g₁ g₂ v hg₁ hg₂
  let N (a : ℝ) := (sourceActiveLevels B[A] hB a).card
  let ρ : Measure ℝ := volume.restrict (Ioi aStar)
  have hρ : ρ ≤ volume.restrict (Ioi a₀) := Measure.restrict_mono (Ioi_subset_Ioi hlate) le_rfl
  have htail' (i : ι) : ∀ᵐ a ∂ρ,
      H[h, δ] a ^ (-((N a : ℝ) / 32)) * joinFarMoment (H[h, δ] a) 5
        (fun z ↦ c i (a, z)) ≤ H[h, δ] a ^ 3 := by
    have hm' := ae_mono hρ (ae_all_iff.mpr (hm i))
    filter_upwards [hm', hsmall] with a hma hsa
    exact joinFarMoment_le_cube_of_full_moment (mul_pos hh (Real.exp_pos _)) hC (N a) hsa
      (hma 5).1 (hma (5 + (N a + 3))).1 (hma (5 + (N a + 3))).2
  let F₁ := fun i (x : ST) ↦ joinSpatialCommutator h δ x.1 (c₁ i) wₐ (joinT1Symbol i) x.2
  let F₂ := fun i (x : ST) ↦ joinSpatialCommutator h δ x.1 (c₂ i) w (joinT2Symbol i) x.2
  have h₁ (i : T₁Index) := memLp_join_bracket_term (γ := γ) (K := K)
    ht hA hB hh hh₁ hδ hs hdelay hStar hM true (hc₁ i) hwₐ
    (measurable_norm_joinT1Symbol i).1 (measurable_norm_joinT1Symbol i).2
    (ae_mono hρ (hm₁ i)) (fun n ↦ ae_mono hρ ((hfull₁ i n).mono fun _ h ↦ h.1))
    (htail' (Sum.inl i)) hg₁
  have h₂ (i : T₂Index) := memLp_join_bracket_term (γ := γ) (K := K)
    ht hA hB hh hh₁ hδ hs hdelay hStar hM false (hc₂ i) hw
    (measurable_norm_joinT2Symbol i).1 (measurable_norm_joinT2Symbol i).2
    (ae_mono hρ (hm₂ i)) (fun n ↦ ae_mono hρ ((hfull₂ i n).mono fun _ h ↦ h.1))
    (htail' (Sum.inr i))
    (by simpa only [mul_one] using hg₂)
  let cost := D₀ * L[h, δ, aStar] ^ (-(3 / 4) : ℝ)
  obtain ⟨hmF₁, hnF₁⟩ := memLp_join_profile_sum (μ := μ) (F := F₁) (b := cost * lpNorm g₁ 2 μ)
    Finset.univ (fun i _ ↦ h₁ i)
  obtain ⟨hmF₂, hnF₂⟩ := memLp_join_profile_sum (μ := μ) (F := F₂) (b := cost * lpNorm g₂ 2 μ)
    Finset.univ (fun i _ ↦ by simpa only [mul_one] using h₂ i)
  have heq : v = joinedErrorProfile H[h, δ] f[γ, δ, A, t] (fun x ↦ ∑ i, F₁ i x) +
      joinedErrorProfile H[h, δ] f[γ, δ, A, t] (fun x ↦ ∑ i, F₂ i x) := by
    funext x
    simp only [v, joinT1T2Bracket, joinedErrorProfile, Pi.add_apply, smul_add, F₁, F₂]
  rw [heq]
  refine ⟨hmF₁.add hmF₂, (lpNorm_add_le hmF₁ (by norm_num)).trans ((add_le_add hnF₁ hnF₂).trans ?_)⟩
  have hcost : 0 ≤ cost := mul_nonneg hD₀
    (Real.rpow_nonneg (zero_le_one.trans hStar.2.1) _)
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  change (4 : ℝ) * (cost * lpNorm g₁ 2 μ) + (13 : ℝ) * (cost * lpNorm g₂ 2 μ) ≤ _
  calc
    _ ≤ 13 * (cost * lpNorm g₁ 2 μ) + 13 * (cost * lpNorm g₂ 2 μ) :=
      add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hcost lpNorm_nonneg)) le_rfl
    _ = _ := by dsimp only [cost]; ring

end NLW
