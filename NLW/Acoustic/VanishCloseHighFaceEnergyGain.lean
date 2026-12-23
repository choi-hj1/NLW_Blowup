module

public import NLW.Acoustic.VanishCloseBandSumGapRate
public import NLW.Acoustic.VanishCloseHighFaceEnergyForm
public import NLW.Acoustic.VanishCloseHighFaceEnergyProfile

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols with a gain

Section 8.8, Lemma 8.13: by (8.27) the difference `Q M_± - Q P_±` has order zero with a gain
`O(k⁻²)`, and the error in the equation for `M_±`, divided by the scale `h`, is `O(h^(7/2))`. The
tests with these factors are symbols of order zero with constants which tend to zero, and their
pairings tend to zero.

* `tendsto_pairing_of_gain`: pairings of such symbols.
* `VanishCloseBandSumCoefficients.contDiff_profile`: smoothness of tests times functions of the magnitude
  and the rapid angle.
* `VanishCloseBandSumCoefficients.exists_logRate_jets`: the logarithmic rate of the magnitude.
* `VanishCloseHighForm.contDiffOn_defect`: smoothness of the defects.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Pair" => vanishCloseBandSumPairing

/-- If a sequence of symbols times numbers which tend to infinity has order zero, then its pairings with
bounded states tend to zero. -/
theorem tendsto_pairing_of_gain {K : Set Space} (hK : IsCompact K) {f : ℕ → PT → ℝ} {G : ℕ → ℝ}
    (hG₀ : ∀ m, 0 < G m) (hG : Tendsto G atTop atTop)
    (hf : VanishCloseBandSumSymbol K 0 fun m p ↦ G m * f m p) {u v : ℕ → FT → ℂ}
    (hum : ∀ m, Measurable (u m)) (hvm : ∀ m, Measurable (v m)) (hu : ∀ m, MemLp (u m) 2 MFT)
    (hv : ∀ m, MemLp (v m) 2 MFT) (huB : ∃ B : ℝ, ∀ m, lpNorm (u m) 2 MFT ≤ B)
    (hvB : ∃ B : ℝ, ∀ m, lpNorm (v m) 2 MFT ≤ B) :
    Tendsto (fun m ↦ Pair (f m) (u m) (v m)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_bandSumPairing_bound hK hf le_rfl
  obtain ⟨B₁, hB₁⟩ := huB
  obtain ⟨B₂, hB₂⟩ := hvB
  have hB₁₀ : 0 ≤ B₁ := lpNorm_nonneg.trans (hB₁ 0)
  have hz : Tendsto (fun m ↦ C * B₁ * B₂ / G m) atTop (𝓝 0) := hG.const_div_atTop _
  refine squeeze_zero_norm (fun m ↦ ?_) hz
  have h' := h m (u m) (v m) (hum m) (hvm m) (hu m) (hv m)
  rw [vanishCloseBandSumPairing_symbol_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hG₀ m)] at h'
  rw [le_div_iff₀ (hG₀ m), mul_comm]
  exact h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hB₁ m) hC) (hB₂ m) lpNorm_nonneg (by positivity))

/-- The logarithmic derivatives of `k ∂ₖ f`. -/
theorem iteratedLogDeriv_shift (n : ℕ) (f : ℝ → ℝ) :
    iteratedLogDeriv n (iteratedLogDeriv 1 f) = iteratedLogDeriv (n + 1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [iteratedLogDeriv_succ, ih, ← iteratedLogDeriv_succ]

namespace VanishCloseHighForm

variable {V : ℝ → ℝ} {a k₀ : ℝ} {e D : Fin 3 → ℝ → ℝ → ℝ} (hE : VanishCloseHighForm V a k₀ e D)

private theorem isOpen_domain : IsOpen (Ioi k₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ

include hE

/-- The partial derivatives of an entry. -/
theorem partials (i : Fin 3) {k θ : ℝ} (hk : k₀ < k) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ e i p.1 p.2) (fderiv ℝ (fun p : ℝ × ℝ ↦ e i p.1 p.2) (k, θ)) (k, θ) ∧
    fderiv ℝ (fun p : ℝ × ℝ ↦ e i p.1 p.2) (k, θ) (1, 0) = deriv (fun q ↦ e i q θ) k ∧
    fderiv ℝ (fun p : ℝ × ℝ ↦ e i p.1 p.2) (k, θ) (0, 1) = deriv (e i k) θ := by
  have hd := (((hE.smooth i).contDiffAt (isOpen_domain.mem_nhds
    (show (k, θ) ∈ _ from ⟨hk, mem_univ θ⟩))).differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd, ?_, ?_⟩
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (q, θ)) k hd
      ((hasDerivAt_id k).prodMk (hasDerivAt_const k θ))).deriv.symm
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (k, q)) θ hd
      ((hasDerivAt_const θ k).prodMk (hasDerivAt_id θ))).deriv.symm

/-- The partial derivatives are jointly smooth. -/
theorem contDiffOn_partials (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedLogDeriv 1 (fun q ↦ e i q p.2) p.1) (Ioi k₀ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (e i p.1) p.2) (Ioi k₀ ×ˢ univ) := by
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_domain).1 (hE.smooth i)).2
  constructor
  · refine (contDiffOn_fst.mul (hD.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ)))))).congr
      fun p hp ↦ ?_
    rw [(hE.partials i hp.1).2.1]
    rfl
  · refine (hD.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
    exact (hE.partials i hp.1).2.2.symm

/-- The defects are jointly smooth when the potential is. -/
theorem contDiffOn_defect (hV : ContDiff ℝ ∞ V) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ D i p.1 p.2) (Ioi k₀ ×ˢ univ) := by
  have hk (p : ℝ × ℝ) (hp : p ∈ Ioi k₀ ×ˢ (univ : Set ℝ)) : p.1 ≠ 0 :=
    ((zero_lt_one.trans_le hE.one_le).trans hp.1).ne'
  have h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 + V p.2 / p.1) (Ioi k₀ ×ˢ univ) :=
    contDiffOn_fst.add ((hV.comp contDiff_snd).contDiffOn.div contDiffOn_fst hk)
  have h (i : Fin 3) := (hE.contDiffOn_partials i).2
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ (2 : ℝ)) (Ioi k₀ ×ˢ univ) := contDiffOn_const
  have ho : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Ioi k₀ ×ˢ univ) := contDiffOn_const
  fin_cases i
  · exact ((h 0).sub ((hc.mul (hE.smooth 1)).mul h₁)).congr fun p hp ↦
      (hE.displacement p.2 p.1 hp.1).symm
  · exact (((h 1).add ((ho.add (hE.smooth 0)).mul contDiffOn_fst)).sub
      ((ho.add (hE.smooth 2)).mul h₁)).congr fun p hp ↦ (hE.mixed p.2 p.1 hp.1).symm
  · exact ((h 2).add ((hc.mul (hE.smooth 1)).mul contDiffOn_fst)).congr fun p hp ↦
      (hE.velocity p.2 p.1 hp.1).symm

end VanishCloseHighForm

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {Db κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)

include hS

/-- A smooth test supported at magnitudes above `k₁ > k₀`, times a function of the magnitude and an angle
which is smooth for magnitudes above `k₀`, is smooth. -/
theorem contDiff_profile {m : ℕ} {q : PT → ℝ} (hq : ContDiff ℝ ∞ q) {k₀ k₁ : ℝ} (hk : k₀ < k₁)
    (hsup : ∀ p, q p ≠ 0 → k₁ ≤ S.bandSumMagnitude m p) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Ioi k₀ ×ˢ univ)) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) :
    ContDiff ℝ ∞ fun p : PT ↦ q p * φ (S.bandSumMagnitude m p, ϑ p.1) := by
  have hks := hS.contDiff_magnitude m
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  by_cases hp : p ∈ tsupport q
  · have h : k₁ ≤ S.bandSumMagnitude m p :=
      closure_minimal (fun p hp ↦ hsup p hp) (isClosed_le continuous_const hks.continuous) hp
    have h' := hφ.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (S.bandSumMagnitude m p, ϑ p.1) ∈ _ from ⟨hk.trans_le h, mem_univ _⟩))
    exact hq.contDiffAt.mul (h'.comp p (hks.contDiffAt.prodMk (hϑ.comp contDiff_fst).contDiffAt))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with p' hp'
    rw [show q p' = 0 from hp', zero_mul]

/-- The logarithmic rate of the magnitude at a fixed radian covector has order zero. -/
theorem exists_logRate_jets : ∃ C ≥ (0 : ℝ), ∀ m t,
    VanishCloseBandSumJets 0 C (fun w ↦ S.bandSumLogRate m (t, w)) := by
  obtain ⟨A, hA, hj⟩ := hS.exists_symbol_jets
  refine ⟨|-δ| + 2 ^ 14 * (A * A), by positivity, fun m t ↦ ?_⟩
  obtain ⟨-, h₂, h₃, -⟩ := hj m t
  have h := h₃.mul h₂
  rw [add_neg_cancel] at h
  have he : (fun w ↦ S.bandSumLogRate m (t, w)) = fun w ↦ -δ +
      deriv (fun r ↦ S.bandSumRoot m (r, w)) t * (S.bandSumRoot m (t, w))⁻¹ := by
    funext w
    have hH := S.bandScale_pos m t
    have hr := hS.root_pos m (t, w)
    have hd : HasDerivAt (fun r ↦ S.bandSumRoot m (r, w)) (deriv (fun r ↦ S.bandSumRoot m (r, w)) t) t :=
      ((((hS.contDiff_root m).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)) t).hasDerivAt
    have h₁ := (hasDerivAt_bandScale (S := S) m t).fun_mul hd
    have h₂ : (fun r ↦ S.bandSumMagnitude m (r, w)) =
        fun r ↦ S.bandScale m r * S.bandSumRoot m (r, w) := funext fun r ↦ S.bandSumMagnitude_eq m (r, w)
    rw [bandSumLogRate, vanishCloseBandSumTime_eq_deriv (hS.contDiff_magnitude m).contDiffAt, h₂,
      h₁.deriv, bandSumMagnitude_eq]
    field_simp
  rw [he]
  exact (VanishCloseBandSumJets.const (-δ)).add h

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
