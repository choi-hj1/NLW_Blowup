module

public import NLW.Angular.JointSuccessor
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.CharacteristicJets
import NLW.Angular.CharacteristicWeight
import NLW.Angular.InverseLabelJets
import NLW.Angular.JetMultipliers
import NLW.Angular.JetProducts
import NLW.Angular.LabelRapidIntegral
import NLW.Angular.TransportDecay
import NLW.Angular.UniformCharacteristics
import NLW.Angular.UniformForcedWave
import NLW.Angular.UniformIncidentCover
import NLW.Angular.UniformLineSource
import NLW.Angular.UniformOffIncident
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Resonant transport estimates in the inward recursion

The zero-data angular transport adds a radial primitive at order `i - 1`.
The fixed damping and the lifted incident characteristics preserve the scalar
cost of the forcing in every weighted slow jet.
-/

public section

open Set
open scoped BigOperators ContDiff Interval

namespace NLW

open SlowProfile

noncomputable section

section LabelIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

private theorem label_uniqueDiffOn (a : ℝ) :
    UniqueDiffOn ℝ (Ici a ×ˢ (univ : Set E)) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private theorem label_jet_direction {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) {p : ℝ × E} (hp : p ∈ Ici a ×ˢ univ)
    {n : ℕ} (v : ℝ × E) (m : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q v)
        (Ici a ×ˢ univ) p m =
      iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p (Fin.snoc m v) := by
  rw [iteratedFDerivWithin_clm_apply_const_apply (label_uniqueDiffOn a)
    (hf.fderivWithin (m := ∞) (label_uniqueDiffOn a) (by simp)) (by simp) hp,
    iteratedFDerivWithin_succ_apply_right (label_uniqueDiffOn a) hp,
    Fin.init_snoc, Fin.snoc_last]

private theorem norm_label_jet_direction_le {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) {p : ℝ × E} (hp : p ∈ Ici a ×ˢ univ)
    (n : ℕ) (v : ℝ × E) :
    ‖iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q v)
        (Ici a ×ˢ univ) p‖ ≤
      ‖iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p‖ * ‖v‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro m
  rw [label_jet_direction hf hp]
  refine (ContinuousMultilinearMap.le_opNorm
    (iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p) (Fin.snoc m v)).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

private theorem label_jet_snoc_split {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) {p : ℝ × E} (hp : p ∈ Ici a ×ˢ univ)
    {n : ℕ} (v : ℝ × E) (m : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p (Fin.snoc m v) =
      v.1 * iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q (1, 0))
        (Ici a ×ˢ univ) p m +
      iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ f (Ici a ×ˢ univ) q (0, v.2))
        (Ici a ×ˢ univ) p m := by
  rw [label_jet_direction hf hp, label_jet_direction hf hp]
  let L := (iteratedFDerivWithin ℝ (n + 1) f (Ici a ×ˢ univ) p).toMultilinearMap
  change L (Fin.snoc m v) = v.1 * L (Fin.snoc m (1, 0)) + L (Fin.snoc m (0, v.2))
  have hv : v = v.1 • (1, (0 : E)) + (0, v.2) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  conv_lhs => rw [hv]
  rw [L.snoc_add, L.snoc_smul, RingHom.id_apply, smul_eq_mul]

/-- Up to order `n`, source jet bounds with a common constant control the integral jet
of order `n`. The constant is independent of the source and the nonnegative label weight. -/
private theorem exists_norm_iteratedFDerivWithin_labelDampedIntegral_le_until {b : ℝ}
    (hb : 0 < b) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a e : ℝ} {g : ℝ × E → ℝ} {W : E → ℝ} {M : ℝ},
      0 ≤ a → ContDiffOn ℝ ∞ g (Ici a ×ˢ univ) → (∀ z, 0 ≤ W z) → 0 ≤ M →
      (∀ k ≤ n, ∀ p ∈ Ici a ×ˢ univ, p.1 ≤ e →
        (W p.2 * (1 + |p.1|) ^ j) * ‖iteratedFDerivWithin ℝ k g (Ici a ×ˢ univ) p‖ ≤ M) →
      ∀ p ∈ Ici a ×ˢ univ, p.1 ≤ e →
        (W p.2 * (1 + |p.1|) ^ j) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b a g) (Ici a ×ˢ univ) p‖ ≤ C * M := by
  induction n with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_nonneg_abs_dampedIntegral_mul_pow_le hb j
    refine ⟨C, hC, ?_⟩
    rintro a e g W M ha hg hW hM hs ⟨t, z⟩ hp he
    let F (s : ℝ) := W z * g (max a s, z)
    have hcont : ContinuousOn (fun s ↦ g (s, z)) (Ici a) :=
      hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, mem_univ _⟩)
    have hF : Continuous F := continuous_const.mul (continuousOn_univ.mp
      (hcont.comp (continuous_const.max continuous_id).continuousOn (fun _ _ ↦ le_max_left _ _)))
    have ht : a ≤ t := hp.1
    have hse (r : ℝ) (hr : r ∈ Icc a t) : |F r| * (1 + r) ^ j ≤ M := by
      simpa only [F, max_eq_right hr.1, abs_mul, abs_of_nonneg (hW z), mul_right_comm,
        Real.norm_eq_abs, abs_of_nonneg (ha.trans hr.1), norm_iteratedFDerivWithin_zero] using
        hs 0 le_rfl (r, z) ⟨hr.1, mem_univ _⟩ (hr.2.trans he)
    have hEq : dampedIntegral b a F t = W z * labelDampedIntegral b a g (t, z) := by
      unfold labelDampedIntegral dampedIntegral
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht] at hr
      simp only [F, max_eq_right hr.1]
      ring
    have hbnd := h (b := b) ha ht le_rfl hM hF hse
    rw [hEq, abs_mul, abs_of_nonneg (hW z)] at hbnd
    simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_nonneg (ha.trans ht),
      mul_right_comm] using hbnd
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨1 + |b| * C + C, by positivity, ?_⟩
    intro a e g W M ha hg hW hM hs p hp he
    let S : Set (ℝ × E) := Ici a ×ˢ univ
    let U := labelDampedIntegral b a g
    let weight := W p.2 * (1 + |p.1|) ^ j
    have hweight : 0 ≤ weight := mul_nonneg (hW _) (by positivity)
    have hU : ContDiffOn ℝ ∞ U S := contDiffOn_labelDampedIntegral hg
    have hUn : weight * ‖iteratedFDerivWithin ℝ n U S p‖ ≤ C * M :=
      h ha hg hW hM (fun k hk ↦ hs k (Nat.le.step hk)) p hp he
    have hgn : weight * ‖iteratedFDerivWithin ℝ n g S p‖ ≤ M :=
      hs n (Nat.le_succ _) p hp he
    let T (q : ℝ × E) := fderivWithin ℝ U S q (1, 0)
    have hT : weight * ‖iteratedFDerivWithin ℝ n T S p‖ ≤ (1 + |b| * C) * M := by
      have heq : EqOn T (g - b • U) S := fderivWithin_labelDampedIntegral_time hg
      have hbn : ContDiffOn ℝ ∞ (b • U) S := hU.const_smul b
      rw [iteratedFDerivWithin_congr heq hp,
        iteratedFDerivWithin_sub_apply ((hg.of_le (by simp)).contDiffWithinAt hp)
          ((hbn.of_le (by simp)).contDiffWithinAt hp) (label_uniqueDiffOn a) hp,
        iteratedFDerivWithin_const_smul_apply ((hU.of_le (by simp)).contDiffWithinAt hp)
          (label_uniqueDiffOn a) hp]
      calc
        _ ≤ weight * (‖iteratedFDerivWithin ℝ n g S p‖ +
            ‖b • iteratedFDerivWithin ℝ n U S p‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hweight
        _ = weight * ‖iteratedFDerivWithin ℝ n g S p‖ +
            |b| * (weight * ‖iteratedFDerivWithin ℝ n U S p‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          ring
        _ ≤ M + |b| * (C * M) :=
          add_le_add hgn (mul_le_mul_of_nonneg_left hUn (abs_nonneg b))
        _ = _ := by ring
    have hZ (w : E) : weight * ‖iteratedFDerivWithin ℝ n
        (fun q ↦ fderivWithin ℝ U S q (0, w)) S p‖ ≤ C * (M * ‖w‖) := by
      let G (q : ℝ × E) := fderivWithin ℝ g S q (0, w)
      have hG : ContDiffOn ℝ ∞ G S :=
        (hg.fderivWithin (label_uniqueDiffOn a) (by simp)).clm_apply contDiffOn_const
      rw [iteratedFDerivWithin_congr (fderivWithin_labelDampedIntegral_label hg w) hp]
      refine h ha hG hW (mul_nonneg hM (norm_nonneg _)) (fun k hk q hq hqe ↦ ?_) p hp he
      have hw : ‖((0, w) : ℝ × E)‖ = ‖w‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      calc
        _ ≤ (W q.2 * (1 + |q.1|) ^ j) *
            (‖iteratedFDerivWithin ℝ (k + 1) g S q‖ * ‖((0, w) : ℝ × E)‖) :=
          mul_le_mul_of_nonneg_left (norm_label_jet_direction_le hg hq k (0, w))
            (mul_nonneg (hW _) (by positivity))
        _ = ((W q.2 * (1 + |q.1|) ^ j) *
            ‖iteratedFDerivWithin ℝ (k + 1) g S q‖) * ‖w‖ := by simp only [hw, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hs _ (Nat.succ_le_succ hk) q hq hqe) (norm_nonneg _)
    change weight * ‖iteratedFDerivWithin ℝ (n + 1) U S p‖ ≤ _
    rw [← Real.norm_of_nonneg hweight, ← norm_smul]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    let m := Fin.init v
    let w := v (Fin.last n)
    have hv : Fin.snoc m w = v := Fin.snoc_init_self v
    have hprod : (∏ i, ‖v i‖) = (∏ i, ‖m i‖) * ‖w‖ := Fin.prod_univ_castSucc _
    have hprod₀ : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i)
    have heval {f : ℝ × E → ℝ} {B : ℝ}
        (hB : weight * ‖iteratedFDerivWithin ℝ n f S p‖ ≤ B) :
        weight * ‖iteratedFDerivWithin ℝ n f S p m‖ ≤ B * ∏ i, ‖m i‖ :=
      ((mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ m) hweight).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hB hprod₀)
    have hsplit := label_jet_snoc_split hU hp w m
    rw [hv] at hsplit
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hweight,
      hsplit, hprod]
    calc
      _ ≤ weight * (‖w.1 * iteratedFDerivWithin ℝ n T S p m‖ +
          ‖iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ U S q (0, w.2)) S p m‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hweight
      _ = ‖w.1‖ * (weight * ‖iteratedFDerivWithin ℝ n T S p m‖) +
          weight * ‖iteratedFDerivWithin ℝ n (fun q ↦ fderivWithin ℝ U S q (0, w.2)) S p m‖ := by
        rw [norm_mul]
        ring
      _ ≤ ‖w‖ * (((1 + |b| * C) * M) * ∏ i, ‖m i‖) +
          (C * (M * ‖w‖)) * ∏ i, ‖m i‖ := by
        apply add_le_add
        · exact mul_le_mul (norm_fst_le w) (heval hT) (mul_nonneg hweight (norm_nonneg _))
            (norm_nonneg _)
        · exact (heval (hZ w.2)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_snd_le w) hM) hC) hprod₀)
      _ = _ := by ring

end LabelIntegral

local notation "WavePoint" => ℝ × (ℝ × ℝ) × ℝ
local notation "D[" a "]" => Set.prod (Ici a) (univ : Set ((ℝ × ℝ) × ℝ))

private theorem uniqueDiffOn_slab (a : ℝ) : UniqueDiffOn ℝ D[a] :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private theorem exists_bound_through {P : ℕ → ℝ → Prop}
    (hmono : ∀ k x y, x ≤ y → P k x → P k y)
    (hP : ∀ k, ∃ C : ℝ, P k C) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ k ≤ m, P k C := by
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := hP 0
    refine ⟨max 1 C, le_max_left _ _, fun k hk ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact hmono 0 _ _ (le_max_right _ _) hC
  | succ m ih =>
    obtain ⟨D, hD, hd⟩ := ih
    obtain ⟨C, hC⟩ := hP (m + 1)
    refine ⟨max D C, hD.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact hmono _ _ _ (le_max_right _ _) hC
    · exact hmono _ _ _ (le_max_left _ _) (hd k (Nat.le_of_lt_succ hk))

private theorem weighted_comp_jet_le {a e M K : ℝ} {S : Set (ℝ × ℝ)} {v : ℝ × ℝ}
    {f : WavePoint → ℝ} {X : WavePoint → WavePoint} {m j c : ℕ}
    (hf : ContDiffOn ℝ ∞ f D[a]) (hX : ContDiffOn ℝ ∞ X D[a])
    (htime : ∀ p ∈ D[a], (X p).1 = p.1)
    (hspace : ∀ p ∈ D[a], (X p).2.1 = p.2.1 + (p.1 - 1) • v ∨
      (X p).2.1 = p.2.1 - (p.1 - 1) • v)
    (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hfJet : ∀ k ≤ m, ∀ p ∈ D[a], p.1 ≤ e → profileSlowWeight S (j + c) c (p.1, p.2.1) *
      ‖iteratedFDerivWithin ℝ k f D[a] p‖ ≤ M)
    (hXJet : ∀ k ≤ m, 0 < k → ∀ p ∈ D[a], ‖iteratedFDerivWithin ℝ k X D[a] p‖ ≤ K)
    {k : ℕ} (hk : k ≤ m) {p : WavePoint} (hp : p ∈ D[a]) (he : p.1 ≤ e) :
    profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k (f ∘ X) D[a] p‖ ≤
      ((1 + ‖v‖) ^ c * (m.factorial * K ^ m)) * M := by
  have hmap : MapsTo X D[a] D[a] := fun q hq ↦ ⟨(htime q hq).symm ▸ hq.1, mem_univ _⟩
  let W := profileSlowWeight S (j + c) c ((X p).1, (X p).2.1)
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight ..)
  have hweight : profileSlowWeight S j c (p.1, p.2.1) ≤ (1 + ‖v‖) ^ c * W := by
    unfold W
    rw [htime p hp]
    rcases hspace p hp with h | h
    · rw [h]
      exact profile_slow_weight_le_translate_add S j c p.1 p.2.1 v
    · rw [h]
      exact profile_slow_weight_le_translate_sub S j c p.1 p.2.1 v
  have hd := uniqueDiffOn_slab a
  have hjet := norm_iteratedFDerivWithin_comp_le hf hX (by simp : (k : ℕ∞ω) ≤ ∞)
    hd hd hmap hp (C := M / W) (D := K)
    (fun i hi ↦ (le_div_iff₀ hW).mpr (by
      rw [mul_comm]
      exact hfJet i (hi.trans hk) (X p) (hmap hp) ((htime p hp).trans_le he)))
    (fun i hi him ↦ (hXJet i (him.trans hk) hi p hp).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hK hi))
  have hfactor : (k.factorial : ℝ) * K ^ k ≤ m.factorial * K ^ m :=
    mul_le_mul (Nat.cast_le.mpr (Nat.monotone_factorial hk)) (pow_le_pow_right₀ hK hk)
      (pow_nonneg (zero_le_one.trans hK) _) (Nat.cast_nonneg _)
  have hcoeff : 0 ≤ (1 + ‖v‖) ^ c := pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  calc
    _ ≤ ((1 + ‖v‖) ^ c * W) * _ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ ≤ ((1 + ‖v‖) ^ c * W) * (k.factorial * (M / W) * K ^ k) :=
      mul_le_mul_of_nonneg_left hjet (mul_nonneg hcoeff hW.le)
    _ = (1 + ‖v‖) ^ c * ((k.factorial * K ^ k) * M) := by
      rw [div_eq_mul_inv]
      calc
        _ = (1 + ‖v‖) ^ c * ((k.factorial * K ^ k) * M) * (W * W⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hW.ne', mul_one]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hM) hcoeff

private theorem weighted_mul_jet_le {a e M K : ℝ} {S : Set (ℝ × ℝ)} {f J : WavePoint → ℝ}
    {m j c : ℕ} (hf : ContDiffOn ℝ ∞ f D[a]) (hJ : ContDiffOn ℝ ∞ J D[a])
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hfJet : ∀ k ≤ m, ∀ p ∈ D[a], p.1 ≤ e → profileSlowWeight S j c (p.1, p.2.1) *
      ‖iteratedFDerivWithin ℝ k f D[a] p‖ ≤ M)
    (hJJet : ∀ k ≤ m, ∀ p ∈ D[a], ‖iteratedFDerivWithin ℝ k J D[a] p‖ ≤ K)
    {k : ℕ} (hk : k ≤ m) {p : WavePoint} (hp : p ∈ D[a]) (he : p.1 ≤ e) :
    profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k (fun q ↦ f q * J q) D[a] p‖ ≤ (2 ^ m * K) * M := by
  let W := profileSlowWeight S j c (p.1, p.2.1)
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight ..)
  change W * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_mul_le hf hJ (uniqueDiffOn_slab a) hp (n := k) (by simp)) hW).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (M * K) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        _ = (k.choose i : ℝ) * ((W * ‖iteratedFDerivWithin ℝ i f D[a] p‖) *
            ‖iteratedFDerivWithin ℝ (k - i) J D[a] p‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (hfJet i (hik.trans hk) p hp he) (hJJet (k - i) ((Nat.sub_le _ _).trans hk) p hp)
            (norm_nonneg _) hM) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * (M * K) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [mul_comm M K, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hK hM)

/-- For fixed Burgers coefficients, envelope jet majorants, and output orders,
one constant controls the forced wave for all initial times in `[1/2, 1]`.
The estimate needs source derivatives only through the output order. It retains
the spatial decay exponent `c` and spends `2 * c` additional time powers in the
source. The scalar source loss `L` appears linearly in the output. -/
private theorem exists_uniform_weighted_iteratedFDerivWithin_forcedBurgWave_le_until
    {b n : ℝ} (hb : 0 < b) (v : ℝ × ℝ) (B : ℕ → ℝ) (m j c : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a e L : ℝ} {A : ℝ × ℝ → ℝ} {g : WavePoint → ℝ} {S : Set (ℝ × ℝ)},
      a ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ L → ContDiff ℝ ∞ A →
      (∀ k y, ‖iteratedFDeriv ℝ k A y‖ ≤ B k) →
      (∀ t ≥ a, ∀ y, |n * A y * burgIntegral b t| ≤ 1 / 4) →
      ContDiffOn ℝ ∞ g D[a] →
      (∀ k ≤ m, ∀ p ∈ D[a], p.1 ≤ e → profileSlowWeight S (j + c + c) c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k g D[a] p‖ ≤ L) →
      ∀ p ∈ D[a], p.1 ≤ e → profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (forcedBurgWave b n a v A g) D[a] p‖ ≤ C * L := by
  choose KX hKX hXJet using fun k : ℕ ↦
    exists_uniform_bound_iteratedFDerivWithin_burgCharacteristic (n := n)
      hb v B (k + 1) (Nat.succ_pos k)
  choose KQ hKQ hQJet using fun k : ℕ ↦
    exists_uniform_bound_iteratedFDerivWithin_burgCharacteristicLabel_with_time (n := n)
      hb v B (k + 1) (Nat.succ_pos k)
  choose KJ hKJ hJJet using exists_uniform_bound_iteratedFDerivWithin_burgJacobian (n := n) hb v B
  choose KR hKR hRJet using
    exists_uniform_bound_iteratedFDerivWithin_inv_burgJacobian (n := n) hb B
  choose KI hKI hIJet using fun k : ℕ ↦
    exists_norm_iteratedFDerivWithin_labelDampedIntegral_le_until
      (E := (ℝ × ℝ) × ℝ) hb (j + c) k
  let H (k : ℕ) := max (max (KX k) (KQ k)) (max (KJ k) (max (KR k) (KI k)))
  obtain ⟨K, hK, hKbound⟩ := exists_bound_through (P := fun k C ↦ H k ≤ C)
    (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁) (fun k ↦ ⟨H k, le_rfl⟩) m
  have hXK {k : ℕ} (hk : k ≤ m) : KX k ≤ K :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hKbound k hk))
  have hQK {k : ℕ} (hk : k ≤ m) : KQ k ≤ K :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (hKbound k hk))
  have hJK {k : ℕ} (hk : k ≤ m) : KJ k ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hKbound k hk))
  have hRK {k : ℕ} (hk : k ≤ m) : KR k ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hKbound k hk)))
  have hIK {k : ℕ} (hk : k ≤ m) : KI k ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hKbound k hk)))
  let C₁ : ℝ := (1 + ‖v‖) ^ c * (m.factorial * K ^ m)
  let C₂ : ℝ := 2 ^ m * K
  have hK₀ := zero_le_one.trans hK
  have hC₁ : 0 ≤ C₁ := mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK₀ _))
  have hC₂ : 0 ≤ C₂ := mul_nonneg (pow_nonneg (by norm_num) _) hK₀
  refine ⟨C₁ * (C₂ * (K * (C₂ * C₁))),
    mul_nonneg hC₁ (mul_nonneg hC₂ (mul_nonneg hK₀ (mul_nonneg hC₂ hC₁))), ?_⟩
  intro a e L A g S ha hL hA hAB hsmall hg hgJet p hp he
  let X : WavePoint → WavePoint := fun q ↦ burgCharacteristic b n (A q.2.1) v q.2.1 q.2.2 q.1
  let J : WavePoint → ℝ := fun q ↦ burgJacobian b n (A q.2.1) q.2.2 q.1
  let Q : WavePoint → WavePoint := fun q ↦ (q.1, burgCharacteristicLabel b n v A q)
  let G := forcedBurgCharacteristicSource b n v A g
  let U := labelDampedIntegral b a G
  let R : WavePoint → ℝ := fun q ↦ (J q)⁻¹
  have hL₀ := hL
  have hX : ContDiffOn ℝ ∞ X D[a] := (contDiff_burgCharacteristic_labels hA).contDiffOn
  have hJ : ContDiffOn ℝ ∞ J D[a] := (contDiff_burgJacobian_labels hA).contDiffOn
  have hR : ContDiffOn ℝ ∞ R D[a] := contDiffOn_inv_burgJacobian_labels hA
    (fun q hq ↦ hsmall q.1 hq.1 q.2.1)
  have hQ : ContDiffOn ℝ ∞ Q D[a] := contDiffOn_burgCharacteristicLabel_with_time hA
    (fun q hq ↦ (hsmall q.1 hq _).trans_lt (by norm_num))
  have hXtime : ∀ q ∈ D[a], (X q).1 = q.1 := fun _ _ ↦ rfl
  have hXspace : ∀ q ∈ D[a], (X q).2.1 = q.2.1 + (q.1 - 1) • v ∨
      (X q).2.1 = q.2.1 - (q.1 - 1) • v := fun _ _ ↦ Or.inl rfl
  have hQtime : ∀ q ∈ D[a], (Q q).1 = q.1 := fun _ _ ↦ rfl
  have hQspace : ∀ q ∈ D[a], (Q q).2.1 = q.2.1 + (q.1 - 1) • v ∨
      (Q q).2.1 = q.2.1 - (q.1 - 1) • v := fun _ _ ↦ Or.inr rfl
  have hXbound (k : ℕ) (hk : k ≤ m) (hk₀ : 0 < k) (q : WavePoint) (hq : q ∈ D[a]) :
      ‖iteratedFDerivWithin ℝ k X D[a] q‖ ≤ K := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    exact (hXJet i a A ha.1 hA hAB q hq).trans (hXK ((Nat.le_succ i).trans hk))
  have hQbound (k : ℕ) (hk : k ≤ m) (hk₀ : 0 < k) (q : WavePoint) (hq : q ∈ D[a]) :
      ‖iteratedFDerivWithin ℝ k Q D[a] q‖ ≤ K := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    exact (hQJet i a A ha.1 hA hAB hsmall q hq).trans (hQK ((Nat.le_succ i).trans hk))
  have hPullback : ContDiffOn ℝ ∞ (g ∘ X) D[a] :=
    hg.comp hX (mapsTo_burgCharacteristic_labels a b n v A)
  have hG_eq : G = fun q ↦ (g ∘ X) q * J q := funext fun _ ↦ mul_comm _ _
  have hG : ContDiffOn ℝ ∞ G D[a] := hG_eq.symm ▸ (hPullback.mul hJ)
  have hGbound (k : ℕ) (hk : k ≤ m) (q : WavePoint) (hq : q ∈ D[a]) (hqe : q.1 ≤ e) :
      profileSlowWeight S (j + c) c (q.1, q.2.1) *
        ‖iteratedFDerivWithin ℝ k G D[a] q‖ ≤ C₂ * (C₁ * L) := by
    rw [hG_eq]
    exact weighted_mul_jet_le hPullback hJ (mul_nonneg hC₁ hL₀) hK₀
      (fun i hi r hr hre ↦ weighted_comp_jet_le hg hX hXtime hXspace hL₀ hK hgJet hXbound hi hr hre)
      (fun i hi r hr ↦ (hJJet i a A ha.1 hA hAB r hr).trans (hJK hi)) hk hq hqe
  have hU : ContDiffOn ℝ ∞ U D[a] := contDiffOn_labelDampedIntegral hG
  have hG₀ := mul_nonneg hC₂ (mul_nonneg hC₁ hL₀)
  have hUbound (k : ℕ) (hk : k ≤ m) (q : WavePoint) (hq : q ∈ D[a]) (hqe : q.1 ≤ e) :
      profileSlowWeight S (j + c) c (q.1, q.2.1) *
        ‖iteratedFDerivWithin ℝ k U D[a] q‖ ≤ K * (C₂ * (C₁ * L)) := by
    let W (z : (ℝ × ℝ) × ℝ) := (1 + Metric.infDist z.1 S) ^ c
    have hW (z : (ℝ × ℝ) × ℝ) : 0 ≤ W z :=
      pow_nonneg (add_nonneg zero_le_one Metric.infDist_nonneg) _
    have hweight (r : WavePoint) : W r.2 * (1 + |r.1|) ^ (j + c) =
        profileSlowWeight S (j + c) c (r.1, r.2.1) := mul_comm _ _
    have ha' : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
    rw [← hweight]
    exact (hIJet k ha' hG hW hG₀ (fun i hi r hr hre ↦ hweight r ▸ hGbound i (hi.trans hk) r hr hre)
      q hq hqe).trans (mul_le_mul_of_nonneg_right (hIK hk) hG₀)
  have hwave : forcedBurgWave b n a v A g = (fun q ↦ U q * R q) ∘ Q := by
    funext q
    simp only [forcedBurgWave, forcedBurgCharacteristic_eq_labelDampedIntegral_div,
      Function.comp_apply, U, R, J, Q, G, div_eq_mul_inv]
  rw [hwave]
  have hout := weighted_comp_jet_le (hU.mul hR) hQ hQtime hQspace
    (mul_nonneg hC₂ (mul_nonneg hK₀ hG₀)) hK
    (fun k hk q hq hqe ↦ weighted_mul_jet_le hU hR (mul_nonneg hK₀ hG₀) hK₀ hUbound
      (fun i hi r hr ↦ (hRJet i a A ha.1 hA hAB hsmall r hr).trans (hRK hi)) hk hq hqe)
    hQbound (le_refl m) hp he (j := j) (c := c)
  exact hout.trans_eq (by change C₁ * (C₂ * (K * (C₂ * (C₁ * L)))) = _; ring)


private theorem incidentLineSolution_congr_on_slab {N Λ : ℕ} (A : IncidentLabels N Λ)
    (k : AngularIndex N) {a φ : ℝ} {lam : ℝ × ℝ → ℝ}
    {f g : ProfilePoint → WaveLattice → ℂ} (he : EqOn f g (profileDomain a)) :
    EqOn (A.incidentLineSolution k a φ lam f) (A.incidentLineSolution k a φ lam g)
      (profileDomain a) := by
  intro z hz
  rw [A.incidentLineSolution_eq_covered k, A.incidentLineSolution_eq_covered k]
  unfold coveredLineCoefficients
  refine congrArg (lineWaveCoefficients (A.primitiveGenerator k)) (funext fun θ ↦ ?_)
  apply congrArg Complex.ofReal
  simp only [IncidentLabels.incidentLineWave, forcedBurgWave, forcedBurgCharacteristic, dampedIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1] at ht
  have hslow (x : ℝ × (ℝ × ℝ) × ℝ) (hx : a ≤ x.1) :
      lineForcing (A.primitiveGenerator k) (A.primitiveMultiplicity k) φ
        (A.incidentLineSource k f) x =
      lineForcing (A.primitiveGenerator k) (A.primitiveMultiplicity k) φ
        (A.incidentLineSource k g) x := by
    unfold lineForcing IncidentLabels.incidentLineSource
    rw [he (show (x.1, x.2.1) ∈ profileDomain a from ⟨hx, mem_univ _⟩)]
  let ell := burgCharacteristicLabel (angularDamping N Λ k) (angularTemporal N k)
    (incidentVelocity N Λ k) (incidentAmplitude N Λ lam)
    (z.1, z.2, (A.primitiveMultiplicity k : ℝ) * θ + φ)
  exact congrArg (fun v ↦ Real.exp (-angularDamping N Λ k * (z.1 - t)) *
      (burgJacobian (angularDamping N Λ k) (angularTemporal N k)
        (incidentAmplitude N Λ lam ell.1) ell.2 t * v))
    (hslow (burgCharacteristic (angularDamping N Λ k) (angularTemporal N k)
      (incidentAmplitude N Λ lam ell.1) (incidentVelocity N Λ k) ell.1 ell.2 t) ht.1)

private theorem rapid_of_weighted_jets {a L : ℝ} {S : Set (ℝ × ℝ)} {R : SlowProfile a}
    {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ n j b c (z : profileDomain a),
      profileSlowWeight S b c z * R.jetSeminorm n j z ≤ C n j b c * L) :
    RapidProfile a S R.representative := by
  refine ⟨R.locallyRapid_representative.contDiffOn, fun n j b c ↦ ⟨C n j b c * L, ?_⟩⟩
  intro z hz q
  let w : profileDomain a := ⟨z, hz⟩
  rw [mul_comm (latticeWeight q ^ j), mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((R.summable_jetSeminorm n j w).le_tsum q
    (fun r _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _) (norm_nonneg _)))
    (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans (h n j b c w)

private theorem neg_representative_eq {a : ℝ} (R : SlowProfile a) :
    EqOn (fun w q ↦ -R.representative w q) (-R).representative (profileDomain a) := by
  intro w hw
  funext q
  change -R.representative w q = (-R).representative w q
  rw [R.representative_apply ⟨w, hw⟩, (-R).representative_apply ⟨w, hw⟩]
  rfl

private theorem jet_neg_le {a : ℝ} (R : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (-R).jetSeminorm n j z ≤ R.jetSeminorm n j z := by
  have he : -R = (-1 : ℚ) • R := by rw [neg_smul, one_smul]
  rw [he]
  simpa only [Rat.cast_neg, Rat.cast_one, norm_neg, norm_one, one_mul] using
    (jetSeminorm_rat_smul R (-1 : ℚ) n j z).le

private theorem eq_incident_transport_add_sum {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {a : ℝ} {S : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ} {R : SlowProfile a}
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hR : RapidProfile a S R.representative)
    (hline : ∀ k : AngularIndex N, RapidProfile a S
      ((incidentLabels hN hΛ).incidentLineSolution k a (angularOffset N k) lam
        (-R).representative)) :
    let A := incidentLabels hN hΛ
    IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR =
      A.offIncidentVelocity ha (hR.mul_lattice_damping Λ) +
        ∑ k, A.incidentLineSlowProfile k (hline k) := by
  dsimp only
  let A := incidentLabels hN hΛ
  apply SlowProfile.ext
  intro z q
  rw [IncidentLabels.incident_transport_velocity_apply, add_apply]
  congr 1
  let φ : RapidSeries →+ ℂ :=
    { toFun := fun r ↦ r q
      map_zero' := RapidSeries.zero_apply q
      map_add' := fun r s ↦ RapidSeries.add_apply r s q }
  change _ = φ (eval z (∑ k, A.incidentLineSlowProfile k (hline k)))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = eval z (A.incidentLineSlowProfile k (hline k)) q
  rw [eval_apply, A.incidentLineSlowProfile_apply]
  exact congrFun (incidentLineSolution_congr_on_slab A k (neg_representative_eq R) z.property) q

private theorem off_incident_weighted_jets {ι : Type*} {a e L : ι → ℝ}
    {S : ι → Set (ℝ × ℝ)} {N Λ : ℕ} (A : IncidentLabels N Λ) (hΛ : 0 < Λ)
    (ha : ∀ u, 0 ≤ a u) (hL : ∀ u, 1 ≤ L u) (R : ∀ u, SlowProfile (a u))
    (hR : ∀ u, RapidProfile (a u) (S u) (R u).representative)
    (hsource : ∀ n j b c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
      profileSlowWeight (S u) b c z * (R u).jetSeminorm n j z ≤ C * L u)
    (n j b c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
      profileSlowWeight (S u) b c z *
        (A.offIncidentVelocity (ha u) ((hR u).mul_lattice_damping Λ)).jetSeminorm n j z ≤
          C * L u := by
  let D (q : WaveLattice) : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
  have hD (q : WaveLattice) : ‖D q‖ ≤ ((Λ : ℝ) / 2) ^ 2 * latticeWeight q ^ 4 := by
    change ‖(planarNormSq (latticeVelocity Λ q.1) : ℂ)‖ ≤ _
    rw [Complex.norm_of_nonneg]
    · exact planar_norm_sq_lattice_velocity_le Λ q
    · unfold planarNormSq
      positivity
  let j' := j + 8 + 4 * n + 2 * c
  choose C hC hsrc using fun k : ℕ ↦ hsource k (j' + 4) b c
  let M := ∑ k ∈ Finset.range (n + 1), C k
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hC k
  let hDrapid u := (hR u).mul_lattice_damping Λ
  obtain ⟨K, hK, hoff⟩ :=
    IncidentLabels.exists_uniform_weighted_jet_seminorm_off_incident_velocity_le hΛ n j b c
  refine ⟨K * (((Λ : ℝ) / 2) ^ 2 * M), by positivity, fun u z hz ↦ ?_⟩
  refine hoff A ha hDrapid (show 0 ≤ ((Λ : ℝ) / 2) ^ 2 * M by positivity) hL
    (fun u k hk z hz ↦ ?_) u n le_rfl z hz
  change profileSlowWeight (S u) b c z *
    profileJetSeminorm (a u) (fun w q ↦ D q * (R u).representative w q) k j' z ≤ _
  have he := jetSeminorm_eq_of_representative (multiplierLinearMap D hD (R u))
    (fun w q ↦ D q * (R u).representative w q) (fun w q ↦ by
      rw [multiplierLinearMap_apply, representative_apply]) k j' z
  rw [← he]
  calc
    _ ≤ profileSlowWeight (S u) b c z * (((Λ : ℝ) / 2) ^ 2 *
        (R u).jetSeminorm k (j' + 4) z) :=
      mul_le_mul_of_nonneg_left (jetSeminorm_multiplierLinearMap_le (R u) D hD k j' z)
        (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))
    _ = ((Λ : ℝ) / 2) ^ 2 * (profileSlowWeight (S u) b c z *
        (R u).jetSeminorm k (j' + 4) z) := mul_left_comm _ _ _
    _ ≤ ((Λ : ℝ) / 2) ^ 2 * (M * L u) := by
      refine mul_le_mul_of_nonneg_left ((hsrc k u z hz).trans ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun r _ ↦ hC r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
        (zero_le_one.trans (hL u))
    _ = _ := (mul_assoc _ _ _).symm

/-- The angular resonant contribution to the successor at order `i - 1` is
exactly the radial primitive of the transported velocity. The axial update
is included in the potential from which this contribution is measured. -/
theorem inwardResonantSuccessor_sub_axial_at_pred {a : ℝ} {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) {i : ℕ} (hi : 2 ≤ i)
    (Fa H Gb : ℕ → SlowProfile a) (U : SlowProfile a) :
    inwardResonantSuccessor P d Λ hP hd ℓ i Fa H Gb U (i - 1) - Fa (i - 1) =
      radialPrimitive d U := by
  rw [inwardResonantSuccessor, inwardPrincipalUpdate_of_ne hP hd ℓ _ H Gb (by omega),
    inwardResonantPotentialUpdate, Function.update_self, add_sub_cancel_left]

private theorem weighted_transport_sum_le {a L C K : ℝ} {S : Set (ℝ × ℝ)} {N : ℕ}
    {V U : SlowProfile a} {W : AngularIndex N → SlowProfile a}
    (he : U = V + ∑ k, W k) (n j b c : ℕ) (z : profileDomain a)
    (hV : profileSlowWeight S b c z * V.jetSeminorm n j z ≤ C * L)
    (hW : ∀ k, profileSlowWeight S b c z * (W k).jetSeminorm n j z ≤ K * L) :
    profileSlowWeight S b c z * U.jetSeminorm n j z ≤
      (C + ∑ _k : AngularIndex N, K) * L := by
  let M := profileSlowWeight S b c z
  have hM : 0 ≤ M := zero_le_one.trans (one_le_profile_slow_weight _ _ _ _)
  change M * U.jetSeminorm n j z ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (jetSeminorm_add_le _ _ n j z) hM).trans ?_
  rw [mul_add, add_mul, Finset.sum_mul]
  refine add_le_add hV ((mul_le_mul_of_nonneg_left (jetSeminorm_sum_le Finset.univ W n j z) hM).trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hW k

/-- Source jets up to the observation time suffice for the weighted resonant
velocity estimate. The upper endpoints can vary across the family. -/
theorem exists_uniform_weighted_jetSeminorm_incidentTransportVelocity_until
    {ι : Type*} {a e L : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hL : ∀ u, 1 ≤ L u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (R : ∀ u, SlowProfile (a u))
    (hR : ∀ u, RapidProfile (a u) (S u) (R u).representative)
    (hsource : ∀ n j b c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
      profileSlowWeight (S u) b c z * (R u).jetSeminorm n j z ≤ C * L u)
    (n j b c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
      profileSlowWeight (S u) b c z *
        (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1)
          (hR u)).jetSeminorm n j z ≤ C * L u := by
  let A := incidentLabels hN hΛ
  have hΛ₀ : 0 < Λ := (by decide : 0 < 4).trans_le hΛ
  have ha₀ (u : ι) : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  have hneg (u : ι) : RapidProfile (a u) (S u) (-R u).representative := by
    have h := (hR u).smul (-1)
    have h' : RapidProfile (a u) (S u) (fun z q ↦ -(R u).representative z q) := by
      simpa only [neg_mul, one_mul] using h
    exact h'.congr (neg_representative_eq (R u)).symm
  choose C hC hsrc using fun r s : ℕ ↦ hsource r s (b + c + c) c
  let m := n + (j + 2)
  let M := ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), C r s
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hC r s
  have hCm (r s : ℕ) (h : r + s ≤ m) : C r s ≤ M :=
    (Finset.single_le_sum (fun v _ ↦ hC r v)
      (Finset.mem_range.mpr (by omega : s < m + 1))).trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg (fun s _ ↦ hC r s))
        (Finset.mem_range.mpr (by omega : r < m + 1)))
  have hd (k : AngularIndex N) : 0 < angularDamping N Λ k :=
    (div_pos (pow_pos (Nat.cast_pos.mpr hΛ₀) 2) (by norm_num)).trans_le
      (angular_damping_bounds hN Λ k).1
  choose K hK hforced using fun (k : AngularIndex N) (l : ℕ) ↦
    exists_uniform_weighted_iteratedFDerivWithin_forcedBurgWave_le_until
      (n := angularTemporal N k) (hd k) (incidentVelocity N Λ k) B l b c
  let T := ∑ k : AngularIndex N, ∑ l ∈ Finset.range (m + 1), K k l
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hK k l
  have hKT (k : AngularIndex N) (l : ℕ) (hl : l ≤ m) : K k l ≤ T :=
    (Finset.single_le_sum (fun r _ ↦ hK k r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ hK k l)) (Finset.mem_univ k))
  let D := (2 : ℝ) ^ m * (5 * (Λ : ℝ) ^ 2) * M
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hwave (u : ι) (k : AngularIndex N) (l : ℕ) (hl : l ≤ m)
      (p : WavePoint) (hp : p ∈ D[a u]) (he : p.1 ≤ e u) :
      profileSlowWeight (S u) b c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ l
          (A.incidentLineWave k (a u) (angularOffset N k) (lam u) (-R u).representative)
          D[a u] p‖ ≤ (T * D) * L u := by
    have hfor := hforced k l (a := a u) (e := e u) (S := S u) (ha u)
      (mul_nonneg hD (zero_le_one.trans (hL u)))
      (show ContDiff ℝ ∞ (incidentAmplitude N Λ (lam u)) from
        (contDiff_const.mul (hlam u)).div_const _) (hAmp u) (hquarter u k)
      (A.contDiffOn_incidentLineSource k (-R u) (angularOffset N k))
      (fun d hdl q hq hqe ↦ ?_) p hp he
    · refine hfor.trans ?_
      change K k l * (D * L u) ≤ (T * D) * L u
      rw [mul_assoc T D]
      exact mul_le_mul_of_nonneg_right (hKT k l hl) (mul_nonneg hD (zero_le_one.trans (hL u)))
    · let z : profileDomain (a u) := ⟨(q.1, q.2.1), hq.1, mem_univ _⟩
      have hs := uniform_weighted_joint_jet_incidentLineSource_le_damping_scale
        (U := fun u ↦ {z : profileDomain (a u) | z.val.1 ≤ e u}) (S := S)
        (fun _ ↦ A) (fun u ↦ -R u) (C := M) d (b + c + c) c
        (fun r s hrs u z hz ↦
          (mul_le_mul_of_nonneg_left (jet_neg_le (R u) r s z)
            (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans
            ((hsrc r s u z hz).trans (mul_le_mul_of_nonneg_right
              (hCm r s (hrs.trans_le (hdl.trans hl))) (zero_le_one.trans (hL u)))))
        u k (angularOffset N k) z hqe q.2.2
      refine hs.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (hL u)))
      apply mul_le_mul_of_nonneg_right _ hM
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hdl.trans hl)) (by positivity)
  obtain ⟨Kline, hKline, hlines⟩ :=
    A.exists_uniform_weighted_jet_seminorm_incident_line_le_of_mixed_bounds hN hΛ₀ n j b c
  obtain ⟨hline, hlineBound⟩ := hlines (ι := ι × AngularIndex N) (fun p ↦ p.2)
    (a := fun p ↦ a p.1) (e := fun p ↦ e p.1) (φ := fun p ↦ angularOffset N p.2)
    (L := fun p ↦ L p.1) (S := fun p ↦ S p.1)
    (fun p ↦ hlam p.1) (fun p ↦ hcompact p.1) (fun p ↦ hneg p.1)
    (fun p ↦ hquarter p.1 p.2) (mul_nonneg hT hD) (fun p ↦ zero_le_one.trans (hL p.1))
    (by
      intro p r hr l hl z hz t _ v
      have hsmall (t : ℝ) (ht : t ∈ Ici (a p.1)) (y : ℝ × ℝ) :=
        (hquarter p.1 p.2 t ht y).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)
      have hg := A.contDiffOn_incidentLineWave p.2 (φ := angularOffset N p.2)
        (hlam p.1) (hneg p.1) hsmall
      have hm : r + l ≤ m := by rcases hl with hl | hl <;> omega
      refine (mul_le_mul_of_nonneg_left
        (A.norm_line_mixed_jet_incident_line_wave_le p.2 hg r l z v t)
        (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hwave p.1 p.2 (r + l) hm (z.val.1, z.val.2, t) ⟨z.property.1, mem_univ _⟩ hz)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  obtain ⟨Cv, hCv, hV⟩ := off_incident_weighted_jets A hΛ₀ ha₀ hL R hR hsource n j b c
  let Cl := Kline * (T * D)
  have hCl : 0 ≤ Cl := mul_nonneg hKline (mul_nonneg hT hD)
  refine ⟨Cv + ∑ _k : AngularIndex N, Cl,
    add_nonneg hCv (Finset.sum_nonneg fun _ _ ↦ hCl), fun u z hz ↦ ?_⟩
  exact weighted_transport_sum_le
    (eq_incident_transport_add_sum hN hΛ (hlam u) (hcompact u) (hquarter u) (ha₀ u) (hR u)
      (fun k ↦ hline (u, k))) n j b c z (hV u z hz)
    (fun k ↦ hlineBound (u, k) n le_rfl z hz)

/-- Uniform rapid source jets give uniform rapid jets of the actual zero-data
angular resonant velocity. The same scalar cost appears in the output. -/
theorem exists_uniform_weighted_jetSeminorm_incidentTransportVelocity
    {ι : Type*} {a L : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hL : ∀ u, 1 ≤ L u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (R : ∀ u, SlowProfile (a u))
    (hsource : ∀ n j b c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      profileSlowWeight (S u) b c z * (R u).jetSeminorm n j z ≤ C * L u) :
    ∃ hR : ∀ u, RapidProfile (a u) (S u) (R u).representative,
      ∀ n j b c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
        profileSlowWeight (S u) b c z *
          (IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
            (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1)
            (hR u)).jetSeminorm n j z ≤ C * L u := by
  choose C hC hsrc using hsource
  let hR (u : ι) := rapid_of_weighted_jets (hsrc · · · · u)
  refine ⟨hR, fun n j b c ↦ ?_⟩
  let idx := Σ u, profileDomain (a u)
  obtain ⟨K, hK, hbound⟩ :=
    exists_uniform_weighted_jetSeminorm_incidentTransportVelocity_until (ι := idx)
      (e := fun p ↦ p.2.val.1) hN hΛ (fun p ↦ ha p.1) (fun p ↦ hL p.1)
      (fun p ↦ hlam p.1) (fun p ↦ hcompact p.1) B (fun p ↦ hAmp p.1) (fun p ↦ hquarter p.1)
      (fun p ↦ R p.1) (fun p ↦ hR p.1)
      (fun n j b c ↦ ⟨C n j b c, hC n j b c, fun p z _ ↦ hsrc n j b c p.1 z⟩) n j b c
  exact ⟨K, hK, fun u z ↦ hbound ⟨u, z⟩ z le_rfl⟩

/-- At every order `i ≥ 2`, integrating the known angular resonant residual
with homogeneous initial data gives the added resonant part of `F_{i-1}`.
Its full weighted jet bounds have the same factor `D₁^(8*(i-1))` as the
forcing. The reference sets may vary with the envelopes. -/
theorem exists_uniform_weighted_jetSeminorm_inward_resonant_correction
    {ι : Type*} {a D₁ : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ∀ u, ℕ → SlowProfile (a u)) :
    let A := incidentLabels hN hΛ
    let Gb := fun u ↦ radialPotentialCoeff (a u) c ℓ
    let Fa := fun u ↦ inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
    let R := fun u ↦ inwardResonantKnownResidual A ℓ i (F u) (H u) (Gb u)
    (∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      profileSlowWeight (S u) b s z *
        (inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u)).jetSeminorm n j z ≤
          C * D₁ u ^ (8 * (i - 1))) →
    ∃ hR : ∀ u, RapidProfile (a u) (S u) (R u).representative,
      (∀ u y q,
        let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u)
        (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u) U
          (i - 1) - Fa u (i - 1)) ⟨(a u, y), le_rfl, mem_univ _⟩ q = 0) ∧
      ∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
        let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u)
        profileSlowWeight (S u) b s z *
          (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u) U
            (i - 1) - Fa u (i - 1)).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (i - 1)) := by
  dsimp only
  intro hsource
  let A := incidentLabels hN hΛ
  let R u := inwardResonantKnownResidual A ℓ i (F u) (H u) (radialPotentialCoeff (a u) c ℓ)
  have hsrc : ∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      profileSlowWeight (S u) b s z * (R u).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (i - 1)) := by
    simpa only [R, inwardResonantKnownResidual_eq_inwardKnownResonantResidual] using hsource
  obtain ⟨hR, hU⟩ := exists_uniform_weighted_jetSeminorm_incidentTransportVelocity hN hΛ ha
    (fun u ↦ one_le_pow₀ (hD₁ u)) hlam hcompact B hAmp hquarter R hsrc
  refine ⟨hR, ?_, fun n j b s ↦ ?_⟩
  · intro u y q
    rw [inwardResonantSuccessor_sub_axial_at_pred _ _ _ hi, radialPrimitive_apply,
      latticeRadialPrimitive, IncidentLabels.incident_transport_velocity_initial, zero_div]
  · obtain ⟨C, hC, hvel⟩ := hU n (j + 1) b s
    refine ⟨(A.d : ℝ) / 2 * C, mul_nonneg (by positivity) hC, fun u z ↦ ?_⟩
    rw [inwardResonantSuccessor_sub_axial_at_pred _ _ _ hi]
    refine (mul_le_mul_of_nonneg_left (jetSeminorm_radialPrimitive_le _ _ n j z)
      (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hvel u z) (by positivity)

/-- The weighted correction estimate also holds on a finite slab with a
family-dependent upper endpoint. Each source must be individually rapid so
the half-space characteristic solution is defined, while the common source
bounds are needed only up to the endpoint. -/
theorem exists_uniform_weighted_jetSeminorm_inward_resonant_correction_until
    {ι : Type*} {a e D₁ : ι → ℝ} {S : ι → Set (ℝ × ℝ)} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ∀ u, ℕ → SlowProfile (a u)) :
    let A := incidentLabels hN hΛ
    let Gb := fun u ↦ radialPotentialCoeff (a u) c ℓ
    let Fa := fun u ↦ inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
    let R := fun u ↦ inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u)
    ∀ (hR : ∀ u, RapidProfile (a u) (S u) (R u).representative),
      (∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
        profileSlowWeight (S u) b s z * (R u).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (i - 1))) →
      ∀ n j b s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
        let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u)
        profileSlowWeight (S u) b s z *
          (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u) U
            (i - 1) - Fa u (i - 1)).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (i - 1)) := by
  dsimp only
  intro hR hsource n j b s
  obtain ⟨K, hK, hvel⟩ :=
    exists_uniform_weighted_jetSeminorm_incidentTransportVelocity_until hN hΛ ha
      (fun u ↦ one_le_pow₀ (hD₁ u)) hlam hcompact B hAmp hquarter _ hR hsource n (j + 1) b s
  let A := incidentLabels hN hΛ
  refine ⟨(A.d : ℝ) / 2 * K, mul_nonneg (by positivity) hK, fun u z hz ↦ ?_⟩
  rw [inwardResonantSuccessor_sub_axial_at_pred _ _ _ hi]
  refine (mul_le_mul_of_nonneg_left (jetSeminorm_radialPrimitive_le _ _ n j z)
    (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hvel u z hz) (by positivity)

/-- Uniform unweighted source jets on the short interval through `e ≤ 2`
give uniform jets of the newly integrated angular resonant potential there.
Qualitative rapidity of each residual selects the same half-space solver.
The estimate uses no quantitative source bounds beyond `e`. -/
theorem exists_uniform_jetSeminorm_inward_resonant_correction_short
    {ι : Type*} {a e : ι → ℝ} {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {lam : ι → ℝ × ℝ → ℝ} (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (he : ∀ u, e u ≤ 2)
    (hlam : ∀ u, ContDiff ℝ ∞ (lam u)) (hcompact : ∀ u, HasCompactSupport (lam u))
    (B : ℕ → ℝ)
    (hAmp : ∀ u k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ (lam u)) y‖ ≤ B k)
    (hquarter : ∀ u (k : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ∀ u, ℕ → SlowProfile (a u)) :
    let A := incidentLabels hN hΛ
    let Gb := fun u ↦ radialPotentialCoeff (a u) c ℓ
    let Fa := fun u ↦ inwardAxialPotentialUpdate A.P A.d Λ i (F u) (H u) (Gb u)
    let R := fun u ↦ inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u)
    ∀ (hR : ∀ u, RapidProfile (a u) univ (R u).representative),
      (∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
        (R u).jetSeminorm n j z ≤ C) →
      ∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)), z.val.1 ≤ e u →
        let U := IncidentLabels.incidentTransportVelocity hN hΛ (hlam u) (hcompact u)
          (hquarter u) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR u)
        (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa u) (H u) (Gb u) U
          (i - 1) - Fa u (i - 1)).jetSeminorm n j z ≤ C := by
  dsimp only
  intro hR hsource n j
  let A := incidentLabels hN hΛ
  let R u := inwardKnownResonantResidual A.P A.d Λ ℓ c i (F u) (H u)
  have hweighted (n j b s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u (z : profileDomain (a u)),
      z.val.1 ≤ e u → profileSlowWeight univ b s z * (R u).jetSeminorm n j z ≤ C * 1 := by
    obtain ⟨C, hC, hsrc⟩ := hsource n j
    refine ⟨3 ^ b * C, by positivity, fun u z hz ↦ ?_⟩
    have hz₀ : 0 ≤ z.val.1 := ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1).trans z.property.1
    have hz₂ : z.val.1 ≤ 2 := hz.trans (he u)
    rw [profileSlowWeight, Metric.infDist_zero_of_mem (mem_univ z.val.2), add_zero, one_pow,
      mul_one, mul_one, abs_of_nonneg hz₀]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith only [hz₂] : 1 + z.val.1 ≤ 3) b)
      (hsrc u z hz) ((R u).jetSeminorm_nonneg n j z) (by positivity)
  obtain ⟨K, hK, hbound⟩ :=
    exists_uniform_weighted_jetSeminorm_inward_resonant_correction_until
      (D₁ := fun _ ↦ 1) hN hΛ ha (fun _ ↦ le_rfl) hlam hcompact B hAmp hquarter ℓ c hi F H hR
      (fun n j b s ↦ by simpa only [one_pow] using hweighted n j b s) n j 0 0
  refine ⟨K, hK, fun u z hz ↦ ?_⟩
  simpa only [profileSlowWeight, pow_zero, one_mul, mul_one, one_pow] using hbound u z hz

end

end NLW
