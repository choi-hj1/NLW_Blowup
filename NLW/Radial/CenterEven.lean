module

public import NLW.Radial.RegularCenter
public import NLW.Radial.ModeRegularity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-! # Reflection and smoothness of regular radial modes -/

public section

open Set
open scoped ContDiff Topology

namespace NLW

private theorem neg_mapsTo_center_Icc (r : ℝ) :
    MapsTo (fun x : ℝ => -x) (Icc (-r) r) (Icc (-r) r) :=
  fun _ hx => ⟨neg_le_neg hx.2, neg_le_of_neg_le hx.1⟩

namespace IsRegularCenterSolution

variable {l : ℕ} {r a : ℝ} {h c₁ c₀ u v : ℝ → ℝ}

/-- The regular center equations are covariant under reflection. Position, forcing,
and the zeroth-order coefficient are pulled back, while velocity and the first-order
coefficient are pulled back with a minus sign. -/
theorem reflect (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) :
    IsRegularCenterSolution l r a (fun x => h (-x)) (fun x => -c₁ (-x))
      (fun x => c₀ (-x)) (fun x => u (-x)) (fun x => -v (-x)) := by
  have hneg := neg_mapsTo_center_Icc r
  refine ⟨by simpa only [neg_zero] using hs.value_zero,
    by simp only [neg_zero, hs.velocity_zero],
    (hs.continuous_velocity.comp continuous_neg.continuousOn hneg).neg, ?_, ?_⟩
  · intro x hx
    have hd := (hs.hasDerivWithinAt_position (-x) (hneg hx)).scomp x
      (hasDerivAt_id' x).neg.hasDerivWithinAt hneg
    simp only [neg_smul, one_smul] at hd
    exact hd
  · intro x hx hx0
    have hd := (hs.hasDerivWithinAt_velocity (-x) (hneg hx) (neg_ne_zero.mpr hx0)).scomp x
      (hasDerivAt_id' x).neg.hasDerivWithinAt hneg
    have hd' := hd.neg
    simp only [neg_smul, one_smul, neg_neg, regularCenterSource,
      div_neg, neg_mul, mul_neg] at hd' ⊢
    exact hd'

/-- Even forcing and zeroth-order coefficient and an odd first-order coefficient
make reflection preserve the regular center problem, including the initial value. -/
theorem reflect_of_parity (hs : IsRegularCenterSolution l r a h c₁ c₀ u v)
    (hh : ∀ x ∈ Icc (-r) r, h (-x) = h x)
    (h₁ : ∀ x ∈ Icc (-r) r, c₁ (-x) = -c₁ x)
    (h₀ : ∀ x ∈ Icc (-r) r, c₀ (-x) = c₀ x) :
    IsRegularCenterSolution l r a h c₁ c₀ (fun x => u (-x)) (fun x => -v (-x)) := by
  have hs' := hs.reflect
  refine ⟨hs'.value_zero, hs'.velocity_zero, hs'.continuous_velocity,
    hs'.hasDerivWithinAt_position, ?_⟩
  intro x hx hx0
  simpa only [regularCenterSource, hh x hx, h₁ x hx, h₀ x hx, neg_neg] using
    hs'.hasDerivWithinAt_velocity x hx hx0

/-- A regular differential-equation solution is smooth through the center
when the forcing and coefficients are smooth. -/
theorem contDiffOn (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r)
    (hh : ContDiffOn ℝ ∞ h (Icc (-r) r))
    (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-r) r))
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-r) r)) :
    ContDiffOn ℝ ∞ u (Icc (-r) r) ∧ ContDiffOn ℝ ∞ v (Icc (-r) r) := by
  obtain ⟨hu, hv⟩ := hs.integral_eqs hr.le hh.continuousOn h₁.continuousOn h₀.continuousOn
  exact contDiffOn_of_mode_integral_equations_Icc l hr hh h₀ h₁
    (HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position) hs.continuous_velocity hu hv

/-- Restrict a regular center solution to a smaller symmetric interval. -/
theorem mono (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) {s : ℝ} (hsr : s ≤ r) :
    IsRegularCenterSolution l s a h c₁ c₀ u v := by
  have hsub : Icc (-s) s ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hsr) hsr
  exact ⟨hs.value_zero, hs.velocity_zero, hs.continuous_velocity.mono hsub,
    fun x hx => (hs.hasDerivWithinAt_position x (hsub hx)).mono hsub,
    fun x hx hx0 => (hs.hasDerivWithinAt_velocity x (hsub hx) hx0).mono hsub⟩

private theorem eqOn_positive {U V : ℝ → ℝ}
    (hs : IsRegularCenterSolution l r a h c₁ c₀ u v)
    (ht : IsRegularCenterSolution l r a h c₁ c₀ U V) (hr : 0 < r)
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r)) :
    EqOn u U (Icc 0 r) ∧ EqOn v V (Icc 0 r) := by
  obtain ⟨s, hs0, hsr, u₀, v₀, _, huniq⟩ := exists_regularCenterSolution l hr a hh h₁ h₀
  obtain ⟨eU, eV⟩ := huniq u v (hs.mono hsr)
  obtain ⟨eU', eV'⟩ := huniq U V (ht.mono hsr)
  have hlocal (x : ℝ) (hx : x ∈ Icc (-s) s) : u x = U x ∧ v x = V x :=
    ⟨(eU hx).trans (eU' hx).symm, (eV hx).trans (eV' hx).symm⟩
  have hsub : Icc s r ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) le_rfl
  let w (x : ℝ) : ℝ × ℝ := (u x - U x, v x - V x)
  let b (x : ℝ) := c₁ x - (↑(2 * l + 2 : ℕ) : ℝ) / x
  let dw (x : ℝ) : ℝ × ℝ := ((w x).2, c₀ x * (w x).1 + b x * (w x).2)
  have hcont : ContinuousOn w (Icc s r) :=
    (((HasDerivWithinAt.continuousOn hs.hasDerivWithinAt_position).sub
      (HasDerivWithinAt.continuousOn ht.hasDerivWithinAt_position)).prodMk
      (hs.continuous_velocity.sub ht.continuous_velocity)).mono hsub
  have hderiv (x : ℝ) (hx : x ∈ Ico s r) : HasDerivWithinAt w (dw x) (Ici x) x := by
    have hxpos : 0 < x := hs0.trans_le hx.1
    have hxo : x ∈ Ioo (-r) r := ⟨by linarith, hx.2⟩
    have hxJ : x ∈ Icc (-r) r := Ioo_subset_Icc_self hxo
    have hJ : Icc (-r) r ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxo) Ioo_subset_Icc_self
    have hu := (hs.hasDerivWithinAt_position x hxJ).sub (ht.hasDerivWithinAt_position x hxJ)
    have hv := (hs.hasDerivWithinAt_velocity x hxJ hxpos.ne').sub
      (ht.hasDerivWithinAt_velocity x hxJ hxpos.ne')
    have hd := ((HasDerivWithinAt.prodMk hu hv).hasDerivAt hJ).hasDerivWithinAt (s := Ici x)
    convert hd using 1
    dsimp only [dw, w, b, regularCenterSource]
    congr 1
    ring
  have hb : ContinuousOn b (Icc s r) :=
    (h₁.mono hsub).sub (continuousOn_const.div continuousOn_id
      (fun _ hx => (hs0.trans_le hx.1).ne'))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_const.add (((h₀.mono hsub).norm).add hb.norm) :
      ContinuousOn (fun x => 1 + (‖c₀ x‖ + ‖b x‖)) (Icc s r))
  have hbound (x : ℝ) (hx : x ∈ Ico s r) : ‖dw x‖ ≤ K * ‖w x‖ := by
    have hk : 1 + (‖c₀ x‖ + ‖b x‖) ≤ K := hK (mem_image_of_mem _ (Ico_subset_Icc_self hx))
    have hone : 1 ≤ K := (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hk
    have hsum : ‖c₀ x‖ + ‖b x‖ ≤ K :=
      (le_add_of_nonneg_left zero_le_one).trans hk
    apply norm_prod_le_iff.mpr
    refine ⟨(norm_snd_le (w x)).trans (le_mul_of_one_le_left (norm_nonneg _) hone), ?_⟩
    change ‖c₀ x * (w x).1 + b x * (w x).2‖ ≤ K * ‖w x‖
    calc
      _ ≤ ‖c₀ x‖ * ‖(w x).1‖ + ‖b x‖ * ‖(w x).2‖ := by
        simpa only [norm_mul] using norm_add_le (c₀ x * (w x).1) (b x * (w x).2)
      _ ≤ (‖c₀ x‖ + ‖b x‖) * ‖w x‖ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (w x)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le (w x)) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  have hw : w s = 0 := by
    obtain ⟨e, e'⟩ := hlocal s ⟨by linarith, le_rfl⟩
    simp only [w, e, e', sub_self, Prod.zero_eq_mk]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont hderiv hw hbound
  have hall (x : ℝ) (hx : x ∈ Icc 0 r) : u x = U x ∧ v x = V x := by
    by_cases hxs : x ≤ s
    · exact hlocal x ⟨(neg_nonpos.mpr hs0.le).trans hx.1, hxs⟩
    · have he := hzero x ⟨le_of_not_ge hxs, hx.2⟩
      exact ⟨sub_eq_zero.mp (congrArg Prod.fst he), sub_eq_zero.mp (congrArg Prod.snd he)⟩
  exact ⟨fun x hx => (hall x hx).1, fun x hx => (hall x hx).2⟩

/-- Two regular solutions with the same center value agree on the entire symmetric
interval. Local uniqueness at zero and ordinary uniqueness away from zero suffice. -/
theorem eqOn {U V : ℝ → ℝ} (hs : IsRegularCenterSolution l r a h c₁ c₀ u v)
    (ht : IsRegularCenterSolution l r a h c₁ c₀ U V) (hr : 0 < r)
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r)) :
    EqOn u U (Icc (-r) r) ∧ EqOn v V (Icc (-r) r) := by
  have hp := hs.eqOn_positive ht hr hh h₁ h₀
  have hneg := neg_mapsTo_center_Icc r
  have hn := hs.reflect.eqOn_positive ht.reflect hr (hh.comp continuous_neg.continuousOn hneg)
    (h₁.comp continuous_neg.continuousOn hneg).neg (h₀.comp continuous_neg.continuousOn hneg)
  have hall (x : ℝ) (hx : x ∈ Icc (-r) r) : u x = U x ∧ v x = V x := by
    rcases le_total 0 x with hx0 | hx0
    · exact ⟨hp.1 ⟨hx0, hx.2⟩, hp.2 ⟨hx0, hx.2⟩⟩
    · have hnx : -x ∈ Icc 0 r := ⟨neg_nonneg.mpr hx0, (hneg hx).2⟩
      exact ⟨by simpa only [neg_neg] using hn.1 hnx,
        by simpa only [neg_neg, neg_inj] using hn.2 hnx⟩
  exact ⟨fun x hx => (hall x hx).1, fun x hx => (hall x hx).2⟩

/-- The regular solution has even position and odd velocity wherever the coefficients
have reflection symmetry on its symmetric interval. -/
theorem parity (hs : IsRegularCenterSolution l r a h c₁ c₀ u v) (hr : 0 < r)
    (hh : ContinuousOn h (Icc (-r) r)) (h₁ : ContinuousOn c₁ (Icc (-r) r))
    (h₀ : ContinuousOn c₀ (Icc (-r) r))
    (eh : ∀ x ∈ Icc (-r) r, h (-x) = h x)
    (e₁ : ∀ x ∈ Icc (-r) r, c₁ (-x) = -c₁ x)
    (e₀ : ∀ x ∈ Icc (-r) r, c₀ (-x) = c₀ x) :
    ∀ x ∈ Icc (-r) r, u (-x) = u x ∧ v (-x) = -v x := by
  obtain ⟨eu, ev⟩ := (hs.reflect_of_parity eh e₁ e₀).eqOn hs hr hh h₁ h₀
  intro x hx
  exact ⟨eu hx, neg_eq_iff_eq_neg.mp (ev hx)⟩

/-- Restoring the degree factor in the smooth regular quotient gives a smooth
signed radial mode whose reflection factor is `(-1)^l`. -/
theorem contDiffOn_signedMode (hs : IsRegularCenterSolution l r a h c₁ c₀ u v)
    (hr : 0 < r) (hh : ContDiffOn ℝ ∞ h (Icc (-r) r))
    (h₁ : ContDiffOn ℝ ∞ c₁ (Icc (-r) r))
    (h₀ : ContDiffOn ℝ ∞ c₀ (Icc (-r) r))
    (eh : ∀ x ∈ Icc (-r) r, h (-x) = h x)
    (e₁ : ∀ x ∈ Icc (-r) r, c₁ (-x) = -c₁ x)
    (e₀ : ∀ x ∈ Icc (-r) r, c₀ (-x) = c₀ x) :
    ContDiffOn ℝ ∞ (fun x => x ^ l * u x) (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, (-x) ^ l * u (-x) = (-1 : ℝ) ^ l * (x ^ l * u x) := by
  refine ⟨(contDiffOn_id.pow l).mul (hs.contDiffOn hr hh h₁ h₀).1, ?_⟩
  intro x hx
  rw [(hs.parity hr hh.continuousOn h₁.continuousOn h₀.continuousOn eh e₁ e₀ x hx).1,
    neg_pow, mul_assoc]

end IsRegularCenterSolution

end NLW
