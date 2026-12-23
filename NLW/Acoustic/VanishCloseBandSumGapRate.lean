module

public import NLW.Acoustic.VanishCloseBandSumFactors

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative of a sum over gaps

Section 8.9, proof of Lemma 8.14: the time derivative of `H S_*` is the derivative in the rapid
angle, and terms with one factor `H`, the scale `h` of the paper: the derivatives of the scale, of
the cutoff in `n_j / N`, of the cutoffs in the frequency, and of the forms in the frequency.

* `GraphJoinFailureSequence.bandSumGapSlow`: the slow terms.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.time_gap`: the identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space

/-- A smooth function which vanishes on `[B, ∞)` has zero derivative there. -/
theorem deriv_eq_zero_of_eq_zero_Ici {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (h : ∀ u ≥ B, f u = 0) {u : ℝ} (hu : B ≤ u) : deriv f u = 0 := by
  have hd := (hf.differentiable (by simp) u).hasDerivAt
  have h₁ : HasDerivWithinAt f 0 (Ici u) u :=
    (hasDerivWithinAt_const u (Ici u) (0 : ℝ)).congr (fun v hv ↦ h v (hu.trans hv)) (h u hu)
  exact (uniqueDiffWithinAt_Ici u).eq_deriv _ hd.hasDerivWithinAt h₁

/-- A smooth function which vanishes for `|u| ≥ 3` has zero derivative there. -/
theorem deriv_eq_zero_of_three_le_abs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ u, 3 ≤ |u| → f u = 0) {u : ℝ} (hu : 3 ≤ |u|) : deriv f u = 0 := by
  rcases le_abs.mp hu with h₁ | h₁
  · exact deriv_eq_zero_of_eq_zero_Ici hf (B := 3) (fun v hv ↦ h v (le_abs.mpr (Or.inl hv))) h₁
  · have hg : ContDiff ℝ ∞ (fun v ↦ f (-v)) := hf.comp contDiff_neg
    have h₂ := deriv_eq_zero_of_eq_zero_Ici hg (B := 3)
      (fun v hv ↦ h _ (by rw [abs_neg]; exact le_abs.mpr (Or.inl hv))) h₁
    rw [deriv_comp_neg, neg_neg, neg_eq_zero] at h₂
    exact h₂

/-- The derivative of one term of a sum over gaps along a curve. -/
private theorem hasDerivAt_gapTerm {Φ cut N k θ : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {n w ρ t N' k' θ' : ℝ}
    {q : ℕ} (hΦ : ContDiff ℝ ∞ Φ) (hcut : ContDiff ℝ ∞ cut) (hsupp : ∀ u, 3 ≤ |u| → cut u = 0)
    (hw : 0 < w) (hN : HasDerivAt N N' t) (hN₀ : 0 < N t) (hk : HasDerivAt k k' t)
    (hθ : HasDerivAt θ θ' t) (hT : k t ∈ Ioo (n - 4 * w) (n + 4 * w) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T p.1 p.2) (k t, θ t)) :
    HasDerivAt (fun r ↦ Φ (n / N r) / w ^ q * (cut ((k r - n) / w) * (ρ * T (k r) (θ r))))
      (deriv Φ (n / N t) * (-(n * N') / N t ^ 2) / w ^ q *
          (cut ((k t - n) / w) * (ρ * T (k t) (θ t))) +
        Φ (n / N t) / w ^ (q + 1) * (deriv cut ((k t - n) / w) * (ρ * k' * T (k t) (θ t))) +
        Φ (n / N t) / w ^ q * (cut ((k t - n) / w) *
          (ρ * (k' * deriv (fun v ↦ T v (θ t)) (k t) + θ' * deriv (T (k t)) (θ t))))) t := by
  by_cases hx : |k t - n| ≤ 3 * w
  · obtain ⟨hl, hu⟩ := abs_le.mp hx
    have hd := ((hT ⟨by linarith only [hl, hw], by linarith only [hu, hw]⟩).differentiableAt
      (by simp)).hasFDerivAt
    let L := fderiv ℝ (fun p : ℝ × ℝ ↦ T p.1 p.2) (k t, θ t)
    have h₁ : L (1, 0) = deriv (fun v ↦ T v (θ t)) (k t) :=
      (HasFDerivAt.comp_hasDerivAt (k t) hd ((hasDerivAt_id (k t)).prodMk
        (hasDerivAt_const (k t) (θ t)))).deriv.symm
    have h₂ : L (0, 1) = deriv (T (k t)) (θ t) :=
      (HasFDerivAt.comp_hasDerivAt (θ t) hd ((hasDerivAt_const (θ t) (k t)).prodMk
        (hasDerivAt_id (θ t)))).deriv.symm
    have hL : L (k', θ') = k' * deriv (fun v ↦ T v (θ t)) (k t) + θ' * deriv (T (k t)) (θ t) := by
      have he : ((k', θ') : ℝ × ℝ) = k' • (1, 0) + θ' • (0, 1) := by
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
      rw [he, map_add, map_smul, map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul]
    have hTd' := HasFDerivAt.comp_hasDerivAt t (show HasFDerivAt (fun p : ℝ × ℝ ↦ T p.1 p.2) L
      ((fun r ↦ (k r, θ r)) t) from hd) (hk.prodMk hθ)
    have hTd : HasDerivAt (fun r ↦ T (k r) (θ r)) (L (k', θ')) t := hTd'
    have hΦd : HasDerivAt (fun r ↦ Φ (n / N r)) (deriv Φ (n / N t) * (-(n * N') / N t ^ 2)) t := by
      have h := (hΦ.differentiable (by simp) (n / N t)).hasDerivAt.comp t
        ((hasDerivAt_const t n).div hN hN₀.ne')
      exact h.congr_deriv (by rw [zero_mul, zero_sub])
    have hcd : HasDerivAt (fun r ↦ cut ((k r - n) / w)) (deriv cut ((k t - n) / w) * (k' / w)) t :=
      (hcut.differentiable (by simp) _).hasDerivAt.comp t ((hk.sub_const n).div_const w)
    refine ((hΦd.div_const (w ^ q)).fun_mul (hcd.fun_mul (hTd.const_mul ρ))).congr_deriv ?_
    rw [hL, pow_succ]
    field_simp
    ring
  · have hx' := lt_of_not_ge hx
    have harg {u : ℝ} (hu : 3 * w < |u - n|) : 3 ≤ |(u - n) / w| := by
      rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
      exact hu.le
    have hz : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have habs : ContinuousAt (fun r ↦ |k r - n|) t := (hk.continuousAt.sub continuousAt_const).abs
    refine (hz.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ContinuousAt.eventually_lt continuousAt_const habs hx'] with r hr
      rw [hsupp _ (harg hr), zero_mul, mul_zero]
    · rw [hsupp _ (harg hx'), deriv_eq_zero_of_three_le_abs hcut hsupp (harg hx')]
      simp only [zero_mul, mul_zero, add_zero]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The factor `η k'`, with the rate `k'` of the magnitude at a fixed radian covector. -/
@[expose] def bandSumRateFactor (η : Space → ℝ) (m : ℕ) (_ : ℕ) (p : PT) : ℝ :=
  η p.2.1 * (S.bandSumMagnitude m p * S.bandSumLogRate m p)

/-- The slow terms of the time derivative of `H` times a sum over gaps, divided by `H`. -/
@[expose] def bandSumGapSlow {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (J₀ : ℕ)
    (w : ℕ → ℝ) (Φ : ℝ → ℝ) (q : ℕ) (cut : ℝ → ℝ) (T : ℕ → ℝ → ℝ → ℝ) (θ₀ : ℕ → ℝ) (η : Space → ℝ)
    (m : ℕ) (p : PT) : ℝ :=
  -δ * S.bandSumGap hn hα J₀ w Φ 0 q cut T θ₀ (fun _ _ p ↦ η p.2.1) m p +
    S.bandSumGap hn hα J₀ w (fun u ↦ -(δ / α) * (u * deriv Φ u)) 1 q cut T θ₀
      (fun _ _ p ↦ η p.2.1) m p +
    S.bandSumGap hn hα J₀ w Φ 0 (q + 1) (deriv cut) T θ₀ (S.bandSumRateFactor η) m p +
    S.bandSumGap hn hα J₀ w Φ 0 q cut (fun j u θ ↦ deriv (fun v ↦ T j v θ) u) θ₀
      (S.bandSumRateFactor η) m p

variable {S}

theorem hasDerivAt_bandScale (m : ℕ) (t : ℝ) :
    HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t := by
  have h := ((hasDerivAt_id t).const_mul (-δ)).exp.const_mul (S.k (S.σ m))
  refine h.congr_deriv ?_
  change S.k (S.σ m) * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (S.k (S.σ m) * Real.exp (-δ * t))
  ring

theorem hasDerivAt_bandSumAngle (hδ : 0 < δ) (θ₀ : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (S.bandSumAngle θ₀ m) (S.bandScale m t)⁻¹ t := by
  have hH := S.bandScale_pos m t
  have h := ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_bandScale (S := S) m t).const_mul δ)
    (mul_pos hδ hH).ne').add_const (θ₀ m)
  refine h.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_bandSumLength (α : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (S.bandSumLength α m) (δ / α) t :=
  hasDerivAt_narrow_log_window (S.bandScale_pos m t) (hasDerivAt_bandScale m t)

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Proof of Lemma 8.14: at small scales the time derivative of `H` times a sum over gaps, at a
fixed radian covector, is the sum with the derivative of the payload in the rapid angle, and `H`
times the slow terms. -/
theorem time_gap {n w : ℕ → ℝ} {α c : ℝ} {J₀ : ℕ} (hW : VanishCloseBandSumWindows n w α c J₀)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ₀ : ∀ u ≥ narrowWindowB, Φ u = 0) (q : ℕ) {cut : ℝ → ℝ}
    (hcut : ContDiff ℝ ∞ cut) (hsupp : ∀ u, 3 ≤ |u| → cut u = 0) {T : ℕ → ℝ → ℝ → ℝ}
    (hT : ∀ j ≥ J₀, ∀ θ, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j),
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T j p.1 p.2) (u, θ))
    (θ₀ : ℕ → ℝ) (η : Space → ℝ) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
    (x : Space × Space) (hsm : ContDiffAt ℝ ∞ (fun p ↦ S.bandScale m p.1 *
      S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ 0 q cut T θ₀ (fun _ _ p ↦ η p.2.1) m p) (t, x)) :
    vanishCloseBandSumTime (fun p ↦ S.bandScale m p.1 *
        S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ 0 q cut T θ₀ (fun _ _ p ↦ η p.2.1) m p) (t, x) =
      S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ 0 q cut (fun j u θ ↦ deriv (T j u) θ) θ₀
          (fun _ _ p ↦ η p.2.1) m (t, x) +
        S.bandScale m t * S.bandSumGapSlow hW.tendsto hW.strip_pos J₀ w Φ q cut T θ₀ η m (t, x) := by
  have hα := hW.strip_pos
  have hH := S.bandScale_pos m t
  have hN := (bandSumLength_inv_lt hα ht).1
  let N := S.bandSumLength α m
  let k (r : ℝ) := S.bandSumMagnitude m (r, x)
  let θ := S.bandSumAngle θ₀ m
  let k' := S.bandSumMagnitude m (t, x) * S.bandSumLogRate m (t, x)
  have hk : HasDerivAt k k' t := by
    have hs : ContDiff ℝ ∞ k := (hS.contDiff_magnitude m).comp (contDiff_id.prodMk contDiff_const)
    refine (hs.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
    have h := vanishCloseBandSumTime_eq_deriv (w := x) (t := t) (hS.contDiff_magnitude m).contDiffAt
    simp only [k', bandSumLogRate]
    rw [mul_div_cancel₀ _ (hS.magnitude_pos m (t, x)).ne', h]
  let s₁ := scaledNarrowWindowActive n hW.tendsto hα J₀ (S.bandScale m t / 2)
  let s := scaledNarrowWindowActive n hW.tendsto hα J₀ (S.bandScale m t)
  have hterm (j : ℕ) (hj : j ∈ s₁) := hasDerivAt_gapTerm (n := n j) (w := w j) (ρ := η x.1) (q := q)
    (T := T j) hΦ hcut hsupp (hW.width_pos j) (hasDerivAt_bandSumLength (S := S) α m t) hN hk
    (hasDerivAt_bandSumAngle (S := S) hS.damping_pos θ₀ m t)
    (fun hu ↦ hT j (mem_scaledNarrowWindowActive.mp hj).1 _ _ hu)
  have hsum := (hasDerivAt_bandScale (S := S) m t).fun_mul (HasDerivAt.fun_sum hterm)
  have hev : (fun r ↦ S.bandScale m r * S.bandSumGap hW.tendsto hα J₀ w Φ 0 q cut T θ₀
      (fun _ _ p ↦ η p.2.1) m (r, x)) =ᶠ[𝓝 t] fun r ↦ S.bandScale m r * ∑ j ∈ s₁,
        Φ (n j / N r) / w j ^ q * (cut ((k r - n j) / w j) * (η x.1 * T j (k r) (θ r))) := by
    have h := (bandSumGap_eventuallyEq (S := S) hW.tendsto hα J₀ w hΦ₀ 0 q cut T θ₀
      (fun _ _ p ↦ η p.2.1) m ht x)
    have hc : ContinuousAt (fun r : ℝ ↦ ((r, x) : PT)) t :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.eventually h] with r hr
    rw [hr]
    simp only [vanishCloseGapSum, pow_zero, mul_one]
    rfl
  rw [vanishCloseBandSumTime_eq_deriv hsm, (hsum.congr_of_eventuallyEq hev).deriv]
  -- only the gaps active at the time itself contribute
  have hoff (j : ℕ) (hj : j ∈ s₁) (hj' : j ∉ s) : narrowWindowB ≤ n j / N t := by
    refine (le_div_iff₀ hN).mpr (le_of_lt (lt_of_not_ge fun h ↦ hj' ?_))
    exact mem_scaledNarrowWindowActive.mpr ⟨(mem_scaledNarrowWindowActive.mp hj).1, h⟩
  have hsub : s ⊆ s₁ := scaledNarrowWindowActive_subset_of_le (half_pos hH) (half_le_self hH.le)
  rw [← Finset.sum_subset hsub fun j hj hj' ↦ by
      rw [hΦ₀ _ (hoff j hj hj'), zero_div, zero_mul],
    ← Finset.sum_subset hsub fun j hj hj' ↦ by
      rw [hΦ₀ _ (hoff j hj hj'), deriv_eq_zero_of_eq_zero_Ici hΦ hΦ₀ (hoff j hj hj')]
      simp only [zero_div, zero_mul, add_zero]]
  unfold bandSumGapSlow bandSumGap vanishCloseGapSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw := hW.width_pos j
  change -δ * S.bandScale m t * (Φ (n j / N t) / w j ^ q *
      (cut ((k t - n j) / w j) * (η x.1 * T j (k t) (θ t)))) + S.bandScale m t * _ =
    Φ (n j / N t) * (N t)⁻¹ ^ 0 / w j ^ q * (cut ((k t - n j) / w j) *
      (η x.1 * deriv (T j (k t)) (θ t))) + S.bandScale m t *
      (-δ * (Φ (n j / N t) * (N t)⁻¹ ^ 0 / w j ^ q * (cut ((k t - n j) / w j) *
        (η x.1 * T j (k t) (θ t)))) +
      -(δ / α) * (n j / N t * deriv Φ (n j / N t)) * (N t)⁻¹ ^ 1 / w j ^ q *
        (cut ((k t - n j) / w j) * (η x.1 * T j (k t) (θ t))) +
      Φ (n j / N t) * (N t)⁻¹ ^ 0 / w j ^ (q + 1) * (deriv cut ((k t - n j) / w j) *
        (η x.1 * k' * T j (k t) (θ t))) +
      Φ (n j / N t) * (N t)⁻¹ ^ 0 / w j ^ q * (cut ((k t - n j) / w j) *
        (η x.1 * k' * deriv (fun v ↦ T j v (θ t)) (k t))))
  have hN' : N t ≠ 0 := hN.ne'
  change _ + S.bandScale m t * (deriv Φ (n j / N t) * (-(n j * (δ / α)) / N t ^ 2) / w j ^ q *
      (cut ((k t - n j) / w j) * (η x.1 * T j (k t) (θ t))) +
    Φ (n j / N t) / w j ^ (q + 1) * (deriv cut ((k t - n j) / w j) *
      (η x.1 * k' * T j (k t) (θ t))) +
    Φ (n j / N t) / w j ^ q * (cut ((k t - n j) / w j) * (η x.1 *
      (k' * deriv (fun v ↦ T j v (θ t)) (k t) +
        (S.bandScale m t)⁻¹ * deriv (T j (k t)) (θ t))))) = _
  have hα' := hα.ne'
  have hH' := hH.ne'
  have hw' := hw.ne'
  rw [pow_zero, pow_one, pow_succ]
  field_simp
  ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
