module

public import NLW.Acoustic.VanishCloseLowPreJet
public import NLW.Scalar.FastAngleWeylExtraction

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two metrics in the magnitude slots

Section 8.8, Lemma 8.11, with the Weyl rules of Appendix B.4. The low measures are extracted with a
smooth comparison metric in the magnitude slots, while the frozen metric has finite regularity. At
high frequency the two compactified magnitudes differ by the ratio of the two lengths of the unit
direction, in every spatial jet up to the order of the metrics.

* `LowPreJetClose`: two families of functions with jets approaching each other along a filter.
* `lowPreMagnitude`: the carrier point whose two magnitude slots are multiplied by a product of
  lengths.
* `isLittleO_lowPre_two_metrics`: the comparison of the two symbols.
-/

public section

noncomputable section

open Asymptotics Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

section JetClose

variable {A E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Filter A} {m : ℕ} {e : A → E}

/-- Two families of functions, smooth at the marked points, whose jets are bounded and approach each
other along the filter. -/
structure LowPreJetClose (L : Filter A) (m : ℕ) (e : A → E) (f₁ f₂ : A → E → V) : Prop where
  /-- Regularity of the first family. -/
  left : ∀ a, ContDiffAt ℝ m (f₁ a) (e a)
  /-- Regularity of the second family. -/
  right : ∀ a, ContDiffAt ℝ m (f₂ a) (e a)
  /-- The jets of the second family are bounded. -/
  bounded : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f₂ a) (e a)) =O[L] fun _ ↦ (1 : ℝ)
  /-- The jets approach each other. -/
  close : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f₁ a) (e a) - iteratedFDeriv ℝ k (f₂ a) (e a))
    =o[L] fun _ ↦ (1 : ℝ)

/-- A family with bounded jets is close to itself. -/
theorem LowPreJetClose.refl {f : A → E → V} (hf : ∀ a, ContDiffAt ℝ m (f a) (e a))
    (hb : ∀ k ≤ m, (fun a ↦ iteratedFDeriv ℝ k (f a) (e a)) =O[L] fun _ ↦ (1 : ℝ)) :
    LowPreJetClose L m e f f :=
  ⟨hf, hf, hb, fun k _ ↦ by simpa only [sub_self] using isLittleO_zero (fun _ : A ↦ (1 : ℝ)) L⟩

/-- Pairs of close families are close. -/
theorem LowPreJetClose.prodMk {f₁ f₂ : A → E → V} {g₁ g₂ : A → E → W}
    (hf : LowPreJetClose L m e f₁ f₂) (hg : LowPreJetClose L m e g₁ g₂) :
    LowPreJetClose L m e (fun a x ↦ (f₁ a x, g₁ a x)) fun a x ↦ (f₂ a x, g₂ a x) := by
  refine ⟨fun a ↦ (hf.left a).prodMk (hg.left a), fun a ↦ (hf.right a).prodMk (hg.right a),
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkm : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
    refine (IsBigO.of_norm_le fun a ↦ ?_).trans
      ((hf.bounded k hk).norm_left.add (hg.bounded k hk).norm_left)
    rw [iteratedFDeriv_prodMk (hf.right a) (hg.right a) hkm, ContinuousMultilinearMap.opNorm_prod]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hkm : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
    refine (IsBigO.of_norm_le fun a ↦ ?_).trans_isLittleO
      ((hf.close k hk).norm_left.add (hg.close k hk).norm_left)
    rw [iteratedFDeriv_prodMk (hf.left a) (hg.left a) hkm,
      iteratedFDeriv_prodMk (hf.right a) (hg.right a) hkm]
    have he {i : ℕ} (F₁ F₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) V)
        (G₁ G₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) W) :
        F₁.prod G₁ - F₂.prod G₂ = (F₁ - F₂).prod (G₁ - G₂) := rfl
    rw [he, ContinuousMultilinearMap.opNorm_prod]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Constants approaching each other are close. -/
theorem lowPreJetClose_const {c₁ c₂ : A → V} (hb : c₂ =O[L] fun _ ↦ (1 : ℝ))
    (hc : (fun a ↦ c₁ a - c₂ a) =o[L] fun _ ↦ (1 : ℝ)) :
    LowPreJetClose L m e (fun a _ ↦ c₁ a) fun a _ ↦ c₂ a := by
  refine ⟨fun _ ↦ contDiffAt_const, fun _ ↦ contDiffAt_const, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (isBigO_of_le L fun a ↦ (norm_iteratedFDeriv_zero).le).trans hb
    · simp only [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply]
      exact isBigO_zero _ _
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine (isBigO_of_le L fun a ↦ ?_).trans_isLittleO hc
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun _ : E ↦ c₁ a - c₂ a) (x := e a)]
      exact le_rfl
    · simp only [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, sub_self]
      exact isLittleO_zero _ _

/-- Constants in a compact set. -/
theorem lowPreJetClose_const_self {b : A → V} {K : Set V} (hK : IsCompact K) (hb : ∀ a, b a ∈ K) :
    LowPreJetClose L m e (fun a _ ↦ b a) fun a _ ↦ b a :=
  lowPreJetClose_const (isBigO_lowPre_of_isCompact (F := id) continuous_id hK hb)
    (by simpa only [sub_self] using isLittleO_zero (fun _ : A ↦ (1 : ℝ)) L)

/-- A fixed smooth function at points of a compact set has bounded jets. -/
theorem lowPreJetClose_fixed {f : E → V} (hf : ContDiff ℝ m f) {K : Set E} (hK : IsCompact K)
    (he : ∀ a, e a ∈ K) : LowPreJetClose L m e (fun _ ↦ f) fun _ ↦ f :=
  .refl (fun _ ↦ hf.contDiffAt) fun k hk ↦
    isBigO_lowPre_of_isCompact (hf.continuous_iteratedFDeriv (by exact_mod_cast hk)) hK he

/-- A scalar factor tending to one does not change the limit of the jets. -/
theorem LowPreJetClose.const_mul {f : A → E → ℝ} (hf : LowPreJetClose L m e f f) {c : A → ℝ}
    (hc : Tendsto c L (𝓝 1)) : LowPreJetClose L m e (fun a x ↦ c a * f a x) f := by
  refine ⟨fun a ↦ contDiffAt_const.mul (hf.left a), hf.right, hf.bounded, fun k hk ↦ ?_⟩
  have hkm : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
  have hc₁ : (fun a ↦ c a - 1) =o[L] fun _ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff, ← sub_self (1 : ℝ)]
    exact hc.sub_const 1
  have h := hc₁.smul_isBigO (hf.bounded k hk)
  simp only [smul_eq_mul, mul_one] at h
  refine h.congr_left fun a ↦ ?_
  have he : iteratedFDeriv ℝ k (fun x ↦ c a * f a x) (e a) = c a • iteratedFDeriv ℝ k (f a) (e a) :=
    iteratedFDeriv_const_smul_apply (a := c a) (f := f a) ((hf.left a).of_le hkm)
  rw [he, sub_smul, one_smul]

end JetClose

section Magnitude

/-- Slow phase, position, direction, compactified scales, and the four squared lengths entering the
magnitude. -/
abbrev LowPreMagnitudeAmbient :=
  WeylPhaseAmbient × Space × Space × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

/-- The factor by which the magnitude slots are multiplied. -/
@[expose] def lowPreLength (x : LowPreMagnitudeAmbient) : ℝ :=
  √(x.2.2.2.2.1.1 + x.2.2.2.2.1.2) * √(x.2.2.2.2.2.2 / x.2.2.2.2.2.1)

/-- The carrier point with both magnitude slots multiplied by a product of lengths. -/
@[expose] def lowPreMagnitude (x : LowPreMagnitudeAmbient) : WeylTestAmbient :=
  (x.1, x.2.1, x.2.2.1, compactScaleMul x.2.2.2.1.1 (lowPreLength x),
    compactScaleMul x.2.2.2.1.2 (lowPreLength x))

/-- The squared lengths are positive. -/
private def lowPrePositive : Set LowPreMagnitudeAmbient :=
  {x | 0 < x.2.2.2.2.1.1 + x.2.2.2.2.1.2 ∧ 0 < x.2.2.2.2.2.1 ∧ 0 < x.2.2.2.2.2.2}

private theorem isOpen_lowPrePositive : IsOpen lowPrePositive := by
  have h₁ : Continuous fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.2.1.1 + x.2.2.2.2.1.2 := by
    fun_prop
  have h₂ : Continuous fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.2.2.1 := by fun_prop
  have h₃ : Continuous fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.2.2.2 := by fun_prop
  exact (isOpen_lt continuous_const h₁).inter
    ((isOpen_lt continuous_const h₂).inter (isOpen_lt continuous_const h₃))

private theorem contDiffAt_lowPreLength {x : LowPreMagnitudeAmbient} (hx : x ∈ lowPrePositive) :
    ContDiffAt ℝ ∞ lowPreLength x := by
  obtain ⟨h₁, h₂, h₃⟩ := hx
  have hs : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦
      x.2.2.2.2.1.1 + x.2.2.2.2.1.2) x := by fun_prop
  have hn : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.2.2.2) x := by fun_prop
  have hd : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.2.2.1) x := by fun_prop
  exact (hs.sqrt h₁.ne').mul ((hn.div hd h₂.ne').sqrt (div_pos h₃ h₂).ne')

/-- The region where the magnitudes are smooth. -/
private def lowPreRegion : Set LowPreMagnitudeAmbient :=
  lowPrePositive ∩ (fun x ↦ (1 - x.2.2.2.1.1 + x.2.2.2.1.1 * lowPreLength x,
    1 - x.2.2.2.1.2 + x.2.2.2.1.2 * lowPreLength x)) ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))

private theorem isOpen_lowPreRegion : IsOpen lowPreRegion := by
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_lowPrePositive (isOpen_Ioi.prod isOpen_Ioi)
  have h : ContinuousOn lowPreLength lowPrePositive := fun x hx ↦
    (contDiffAt_lowPreLength hx).continuousAt.continuousWithinAt
  fun_prop

private theorem contDiffAt_lowPreMagnitude {x : LowPreMagnitudeAmbient} (hx : x ∈ lowPreRegion) :
    ContDiffAt ℝ ∞ lowPreMagnitude x := by
  have hr := contDiffAt_lowPreLength hx.1
  have hu : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.1.1) x := by fun_prop
  have hl : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.2.2.2.1.2) x := by fun_prop
  have h₁ : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.1) x := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.2.1) x := by fun_prop
  have h₃ : ContDiffAt ℝ ∞ (fun x : LowPreMagnitudeAmbient ↦ x.2.2.1) x := by fun_prop
  exact h₁.prodMk (h₂.prodMk (h₃.prodMk
    (((hu.mul hr).div ((contDiffAt_const.sub hu).add (hu.mul hr)) (ne_of_gt hx.2.1)).prodMk
      ((hl.mul hr).div ((contDiffAt_const.sub hl).add (hl.mul hr)) (ne_of_gt hx.2.2)))))

/-- The compact set of parameters over which the squared lengths lie between two positive bounds. -/
private def lowPreCompact (r lo hi : ℝ) : Set LowPreMagnitudeAmbient :=
  weylPhaseTorus ×ˢ (closedBall (0 : Space) r ×ˢ (closedBall (0 : Space) 1 ×ˢ
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
      (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) hi) ∩ {z | lo ≤ z.1 + z.2}) ×ˢ (Icc lo hi ×ˢ Icc lo hi)))))

private theorem isCompact_lowPreCompact (r lo hi : ℝ) : IsCompact (lowPreCompact r lo hi) :=
  isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.add continuous_snd))).prod
        (isCompact_Icc.prod isCompact_Icc)))))

private theorem lowPreCompact_subset {r lo hi : ℝ} (hlo : 0 < lo) :
    lowPreCompact r lo hi ⊆ lowPreRegion := by
  rintro x ⟨-, -, -, ⟨hu, hl⟩, ⟨-, hs⟩, ha, hb⟩
  have hs' : 0 < x.2.2.2.2.1.1 + x.2.2.2.2.1.2 := hlo.trans_le hs
  have ha' : 0 < x.2.2.2.2.2.1 := hlo.trans_le ha.1
  have hb' : 0 < x.2.2.2.2.2.2 := hlo.trans_le hb.1
  have hr : 0 < lowPreLength x :=
    mul_pos (Real.sqrt_pos.2 hs') (Real.sqrt_pos.2 (div_pos hb' ha'))
  exact ⟨⟨hs', ha', hb'⟩, compactScaleMul_pos_denominator hu hr,
    compactScaleMul_pos_denominator hl hr⟩

end Magnitude

section Comparison

variable {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Filter A}

/-- Lemma 8.11: comparison of the magnitudes in two metrics. The parameter `c` is the square of the
quotient of the frequency and its bracket, and `α`, `β` are the squared lengths of the unit
direction. When `c` tends to one and `β'` approaches `β`, the test at the magnitude of the second
metric and the test at the magnitude of the first metric times the quotient of the lengths have the
same spatial jets in the limit. -/
theorem isLittleO_lowPre_two_metrics {q : Circle × WeylTestAmbient → V} {m j : ℕ} (hj : j ≤ m)
    (hq : ∀ s, ContDiff ℝ m fun x ↦ q (s, x))
    (hjet : ∀ k ≤ m, Continuous fun w : Circle × WeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    {r lo hi : ℝ} (hlo : 0 < lo) (hlo₁ : lo ≤ 1) (hhi : 1 ≤ hi)
    {s : A → Circle} {p : A → WeylPhaseAmbient} {d y : A → Space} {u l c : A → ℝ}
    {α β β' : A → Space → ℝ} (hp : ∀ a, p a ∈ weylPhaseTorus) (hd : ∀ a, ‖d a‖ ≤ 1)
    (hy : ∀ a, y a ∈ closedBall (0 : Space) r) (hu : ∀ a, u a ∈ Icc (0 : ℝ) 1)
    (hl : ∀ a, l a ∈ Icc (0 : ℝ) 1) (hc : ∀ a, c a ∈ Icc (0 : ℝ) 1) (hc₁ : Tendsto c L (𝓝 1))
    (hα : LowPreJetClose L m y α α) (hβ : LowPreJetClose L m y β' β)
    (hαb : ∀ a, α a (y a) ∈ Icc lo hi) (hβb : ∀ a, β a (y a) ∈ Icc lo hi)
    (hβb' : ∀ a, β' a (y a) ∈ Icc lo hi) :
    (fun a ↦ iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
        (p a, x, d a, (u a, l a), (1 - c a, c a * β a x), (1, 1)))) (y a) -
      iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
        (p a, x, d a, (u a, l a), (1 - c a, c a * α a x), (α a x, β' a x)))) (y a))
      =o[L] fun _ ↦ (1 : ℝ) := by
  have hcp := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_weylPhaseTorus hp
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) hy
  have hcd := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := d)
    (isCompact_closedBall (0 : Space) 1) fun a ↦ mem_closedBall_zero_iff.2 (hd a)
  have hcul := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ (u a, l a))
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun a ↦ ⟨hu a, hl a⟩
  have hcσ : LowPreJetClose L m y (fun a (_ : Space) ↦ 1 - c a) fun _ _ ↦ (0 : ℝ) := by
    refine lowPreJetClose_const (isBigO_zero _ _) ?_
    rw [isLittleO_one_iff]
    simpa only [sub_zero, sub_self] using hc₁.const_sub 1
  have hc1 := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (b := fun _ ↦ ((1 : ℝ), (1 : ℝ))) isCompact_singleton fun _ ↦ mem_singleton _
  have hββ : LowPreJetClose L m y β β := .refl hβ.right hβ.bounded
  have hj₁ := hcp.prodMk (hcy.prodMk (hcd.prodMk (hcul.prodMk
    ((hcσ.prodMk (hββ.const_mul hc₁)).prodMk hc1))))
  have hj₂ := hcp.prodMk (hcy.prodMk (hcd.prodMk (hcul.prodMk
    ((hcσ.prodMk (hα.const_mul hc₁)).prodMk (hα.prodMk hβ)))))
  have hone : (1 : ℝ) ∈ Icc lo hi := ⟨hlo₁, hhi⟩
  have hsum {a : A} {b : ℝ} (hb : b ∈ Icc lo hi) :
      (1 - c a, c a * b) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) hi) ∩ {z | lo ≤ z.1 + z.2} := by
    have hb₀ := hlo.le.trans hb.1
    refine ⟨⟨⟨sub_nonneg.2 (hc a).2, sub_le_self _ (hc a).1⟩, mul_nonneg (hc a).1 hb₀,
      (mul_le_of_le_one_left hb₀ (hc a).2).trans hb.2⟩, ?_⟩
    change lo ≤ 1 - c a + c a * b
    nlinarith only [mul_nonneg (hc a).1 (sub_nonneg.2 hb.1),
      mul_nonneg (sub_nonneg.2 (hc a).2) (sub_nonneg.2 hlo₁)]
  have hsum₀ {b : ℝ} (hb : b ∈ Icc lo hi) :
      ((0 : ℝ), b) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) hi) ∩ {z | lo ≤ z.1 + z.2} :=
    ⟨⟨⟨le_rfl, zero_le_one⟩, hlo.le.trans hb.1, hb.2⟩, hb.1.trans_eq (zero_add b).symm⟩
  have hmem {a : A} {z : ℝ × ℝ} {w : ℝ × ℝ}
      (hz : z ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) hi) ∩ {z | lo ≤ z.1 + z.2})
      (hw : w ∈ Icc lo hi ×ˢ Icc lo hi) :
      (p a, y a, d a, (u a, l a), z, w) ∈ lowPreCompact r lo hi :=
    ⟨hp a, hy a, mem_closedBall_zero_iff.2 (hd a), ⟨hu a, hl a⟩, hz, hw⟩
  have h₁ := isLittleO_lowPre_family_comp (L := L) (s := s) (e := y) hj hq hjet isOpen_lowPreRegion
    (isCompact_lowPreCompact r lo hi) (lowPreCompact_subset hlo)
    (fun x hx ↦ contDiffAt_lowPreMagnitude hx) hj₁.left hj₁.right
    (fun a ↦ hmem (hsum (hβb a)) ⟨hone, hone⟩) (fun a ↦ hmem (hsum₀ (hβb a)) ⟨hone, hone⟩)
    hj₁.bounded hj₁.close
  have h₂ := isLittleO_lowPre_family_comp (L := L) (s := s) (e := y) hj hq hjet isOpen_lowPreRegion
    (isCompact_lowPreCompact r lo hi) (lowPreCompact_subset hlo)
    (fun x hx ↦ contDiffAt_lowPreMagnitude hx) hj₂.left hj₂.right
    (fun a ↦ hmem (hsum (hαb a)) ⟨hαb a, hβb' a⟩) (fun a ↦ hmem (hsum₀ (hαb a)) ⟨hαb a, hβb a⟩)
    hj₂.bounded hj₂.close
  refine (h₁.sub h₂).congr_left fun a ↦ ?_
  have he : iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
        (p a, x, d a, (u a, l a), (0, β a x), (1, 1)))) (y a) =
      iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
        (p a, x, d a, (u a, l a), (0, α a x), (α a x, β a x)))) (y a) := by
    refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j)
    filter_upwards [(hα.left a).continuousAt.eventually (lt_mem_nhds (hlo.trans_le (hαb a).1))]
      with x hx
    have hlen : lowPreLength (p a, x, d a, (u a, l a), (0, β a x), (1, 1)) =
        lowPreLength (p a, x, d a, (u a, l a), (0, α a x), (α a x, β a x)) := by
      change √(0 + β a x) * √(1 / 1) = √(0 + α a x) * √(β a x / α a x)
      rw [zero_add, zero_add, div_one, Real.sqrt_one, mul_one, ← Real.sqrt_mul hx.le,
        mul_div_cancel₀ _ hx.ne']
    simp only [lowPreMagnitude, hlen]
  rw [he]
  abel

/-- The jets of a test at the magnitude of one metric are bounded, uniformly in the frequency, the
scales and the fast angle. -/
theorem isBigO_lowPre_one_metric {q : Circle × WeylTestAmbient → V} {m j : ℕ} (hj : j ≤ m)
    (hq : ∀ s, ContDiff ℝ m fun x ↦ q (s, x))
    (hjet : ∀ k ≤ m, Continuous fun w : Circle × WeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    {r lo hi : ℝ} (hlo : 0 < lo) (hlo₁ : lo ≤ 1) (hhi : 1 ≤ hi)
    {s : A → Circle} {p : A → WeylPhaseAmbient} {d y : A → Space} {u l c : A → ℝ}
    {β : A → Space → ℝ} (hp : ∀ a, p a ∈ weylPhaseTorus) (hd : ∀ a, ‖d a‖ ≤ 1)
    (hy : ∀ a, y a ∈ closedBall (0 : Space) r) (hu : ∀ a, u a ∈ Icc (0 : ℝ) 1)
    (hl : ∀ a, l a ∈ Icc (0 : ℝ) 1) (hc : ∀ a, c a ∈ Icc (0 : ℝ) 1)
    (hβ : LowPreJetClose L m y (fun a x ↦ c a * β a x) fun a x ↦ c a * β a x)
    (hβb : ∀ a, c a * β a (y a) ∈ Icc 0 hi) (hβl : ∀ a, lo ≤ 1 - c a + c a * β a (y a)) :
    (fun a ↦ iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
      (p a, x, d a, (u a, l a), (1 - c a, c a * β a x), (1, 1)))) (y a)) =O[L] fun _ ↦ (1 : ℝ) := by
  have hcp := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_weylPhaseTorus hp
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) hy
  have hcd := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := d)
    (isCompact_closedBall (0 : Space) 1) fun a ↦ mem_closedBall_zero_iff.2 (hd a)
  have hcul := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ (u a, l a))
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun a ↦ ⟨hu a, hl a⟩
  have hcσ := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ 1 - c a)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun a ↦ ⟨sub_nonneg.2 (hc a).2, sub_le_self _ (hc a).1⟩
  have hc1 := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (b := fun _ ↦ ((1 : ℝ), (1 : ℝ))) isCompact_singleton fun _ ↦ mem_singleton _
  have hj₁ := hcp.prodMk (hcy.prodMk (hcd.prodMk (hcul.prodMk ((hcσ.prodMk hβ).prodMk hc1))))
  have hone : (1 : ℝ) ∈ Icc lo hi := ⟨hlo₁, hhi⟩
  exact isBigO_lowPre_family_comp (L := L) (s := s) (e := y) hj hq hjet isOpen_lowPreRegion
    (isCompact_lowPreCompact r lo hi) (lowPreCompact_subset hlo)
    (fun x hx ↦ contDiffAt_lowPreMagnitude hx) hj₁.left
    (fun a ↦ ⟨hp a, hy a, mem_closedBall_zero_iff.2 (hd a), ⟨hu a, hl a⟩,
      ⟨⟨⟨sub_nonneg.2 (hc a).2, sub_le_self _ (hc a).1⟩, hβb a⟩, hβl a⟩, hone, hone⟩) hj₁.bounded

end Comparison

end NLW
