module

public import NLW.Radial.WaveActualCoefficientReciprocal
public import NLW.Radial.JoinedLinearOrderAverage

import all NLW.Acoustic.SeedWaveCoefficient
import NLW.Radial.Differentiated
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial factors of the large coefficient

Lemma 6.2. The left cutoff `χ` is zero for `κ ≤ 1 - ε^(1/8)` and one for `κ ≥ 1 - ε^(1/8)/2`. The
first derivative in `x` of `χ` is of order `ε^(7/8)`, and the derivative in `x` of the right taper
`χ_K`, with its derivatives, is of order `ε`. On `1/2 ≤ κ ≤ K`, `K = radialCut ε`, the derivatives
of `κ R_b - 1` are of order `L K`, see (3.10). -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The left cutoff `χ(κ)`. It vanishes in a neighborhood of `κ ≤ 1 - ε^(1/8)`, and it is one from
`1 - ε^(1/8)/2` on. -/
@[expose] noncomputable def waveActualLeft (ε κ : ℝ) : ℝ :=
  Real.smoothTransition (4 * (κ - (1 - ε ^ (1 / 8 : ℝ))) / ε ^ (1 / 8 : ℝ) - 1)

theorem waveActualLeft_eq_zero {ε κ : ℝ} (hε : 0 < ε)
    (hκ : κ ≤ 1 - 3 / 4 * ε ^ (1 / 8 : ℝ)) : waveActualLeft ε κ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, div_le_iff₀ (Real.rpow_pos_of_pos hε _)]
  linarith only [hκ]

theorem waveActualLeft_eq_one {ε κ : ℝ} (hε : 0 < ε)
    (hκ : 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ κ) : waveActualLeft ε κ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, le_div_iff₀ (Real.rpow_pos_of_pos hε _)]
  linarith only [hκ]

theorem waveActualLeft_scaled {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    waveActualLeft ε (1 + ε * x) = Real.smoothTransition (4 * ε ^ (7 / 8 : ℝ) * x + 3) := by
  have hu := Real.rpow_pos_of_pos hε (1 / 8 : ℝ)
  have hscale : ε / ε ^ (1 / 8 : ℝ) = ε ^ (7 / 8 : ℝ) := by
    calc
      _ = ε ^ (1 : ℝ) / ε ^ (1 / 8 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hε]; norm_num
  rw [waveActualLeft, ← hscale]
  congr 1
  field_simp
  ring

theorem waveActualLeft_mem_Icc (ε κ : ℝ) : waveActualLeft ε κ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem waveActualRight_scaled (ε K x : ℝ) : inwardRadialCutoff ((1 + ε * x) / K) =
    Real.smoothTransition (-(4 * ε / K) * x + (2 - 4 / K)) := by
  rw [inwardRadialCutoff]
  congr 1
  ring

/-- The derivatives of a transition function of `x`. -/
private theorem exists_transition_jets (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {a : ℝ} (b : ℝ), |a| ≤ 4 →
    ∀ z : InwardSpherePoint,
      WaveActualJet n (fun w : InwardSpherePoint => Real.smoothTransition (a * w.1 + b)) z C ∧
      WaveActualJet n (waveActualRadial fun w => Real.smoothTransition (a * w.1 + b)) z
        (C * |a|) := by
  choose B hB hb using exists_abs_iteratedDeriv_seed_affine_transition_le
  let C : ℝ := 1 + 4 ^ (n + 1) * ∑ j ∈ Finset.range (n + 2), B j
  have hS (j : ℕ) (hj : j ≤ n + 1) : B j ≤ ∑ j ∈ Finset.range (n + 2), B j :=
    Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range_succ_iff.2 hj)
  have hS₀ : 0 ≤ ∑ j ∈ Finset.range (n + 2), B j := Finset.sum_nonneg fun i _ => hB i
  have hj₀ (j k : ℕ) (hj : j ≤ n + 1) (hk : k ≤ n + 1) {a : ℝ} (ha : |a| ≤ 4) :
      B j * |a| ^ k ≤ C := by
    refine le_trans (mul_le_mul (hS j hj) ((pow_le_pow_left₀ (abs_nonneg _) ha _).trans
      (pow_le_pow_right₀ (by norm_num) hk)) (by positivity) hS₀) ?_
    change _ ≤ 1 + _
    linarith only [mul_comm (∑ j ∈ Finset.range (n + 2), B j) (4 ^ (n + 1))]
  refine ⟨C, le_add_of_nonneg_right (by positivity), fun {a} b ha z => ?_⟩
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (a * t + b) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  refine ⟨WaveActualJet.of_iteratedDeriv (φ := fun t => Real.smoothTransition (a * t + b))
    (Eventually.of_forall fun s => hs.contDiffAt) fun j hj => (hb j a b z.1).trans
      (hj₀ j j (by omega) (by omega) ha), ?_⟩
  have hd : waveActualRadial (fun w => Real.smoothTransition (a * w.1 + b)) =
      fun w => deriv (fun t : ℝ => Real.smoothTransition (a * t + b)) w.1 := funext fun w => by
    have h₁ := ((hs.differentiable (by simp) w.1).hasDerivAt.comp_hasFDerivAt w
      (ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))).hasFDerivAt).fderiv
    change fderiv ℝ ((fun t : ℝ => Real.smoothTransition (a * t + b)) ∘ Prod.fst) w (1, 0, 0) = _
    rw [h₁]
    change deriv (fun t : ℝ => Real.smoothTransition (a * t + b)) w.1 * 1 = _
    rw [mul_one]
  rw [hd]
  refine WaveActualJet.of_iteratedDeriv (Eventually.of_forall fun s =>
    ((contDiff_infty_iff_deriv.1 hs).2).contDiffAt) fun j hj => ?_
  rw [← iteratedDeriv_succ']
  refine (hb (j + 1) a b z.1).trans ?_
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hj₀ (j + 1) j (by omega) (by omega) ha) (abs_nonneg _)

/-- The two radial cutoffs in the variable `x`. -/
theorem exists_waveActual_cutoff_jets (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {ε K : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ K →
    ∀ z : InwardSpherePoint,
      WaveActualJet n (fun w => waveActualLeft ε (waveActualKappa ε w)) z C ∧
      |waveActualRadial (fun w => waveActualLeft ε (waveActualKappa ε w)) z| ≤
        C * ε ^ (7 / 8 : ℝ) ∧
      WaveActualJet n (fun w => inwardRadialCutoff (waveActualKappa ε w / K)) z C ∧
      WaveActualJet n (waveActualRadial fun w => inwardRadialCutoff (waveActualKappa ε w / K)) z
        (C * ε) := by
  obtain ⟨C, hC, h⟩ := exists_transition_jets n
  refine ⟨4 * C, by linarith only [hC], fun {ε K} hε hε₁ hK z => ?_⟩
  have hC₀ := zero_le_one.trans hC
  have hη : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.le _
  have hη₁ : ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have ha₁ : |4 * ε ^ (7 / 8 : ℝ)| = 4 * ε ^ (7 / 8 : ℝ) := abs_of_nonneg (by positivity)
  have ha₂ : |-(4 * ε / K)| ≤ 4 * ε := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hK
  obtain ⟨h₁, h₂⟩ := h 3 (by rw [ha₁]; linarith only [hη₁] : |4 * ε ^ (7 / 8 : ℝ)| ≤ 4) z
  obtain ⟨h₃, h₄⟩ := h (2 - 4 / K) (ha₂.trans (by linarith only [hε₁])) z
  have e₁ : (fun w => waveActualLeft ε (waveActualKappa ε w)) = fun w : InwardSpherePoint =>
      Real.smoothTransition (4 * ε ^ (7 / 8 : ℝ) * w.1 + 3) :=
    funext fun w => waveActualLeft_scaled hε w.1
  have e₂ : (fun w => inwardRadialCutoff (waveActualKappa ε w / K)) = fun w : InwardSpherePoint =>
      Real.smoothTransition (-(4 * ε / K) * w.1 + (2 - 4 / K)) :=
    funext fun w => waveActualRight_scaled ε K w.1
  rw [e₁, e₂]
  refine ⟨h₁.mono (by linarith only [hC₀]), h₂.abs_le.trans_eq ?_, h₃.mono (by linarith only [hC₀]),
    h₄.mono ((mul_le_mul_of_nonneg_left ha₂ hC₀).trans_eq (by ring))⟩
  rw [ha₁]
  ring

/-- The radial velocity `R_b` as a function of all variables. -/
@[expose] noncomputable def waveActualBase (α L : ℝ) (v : ℝ → ℝ) (ε : ℝ) (w : InwardSpherePoint) :
    ℝ := radialRatio α L v (radialXi α L (waveActualKappa ε w))

private theorem contDiffAt_ratio {α L κ : ℝ} {v : ℝ → ℝ} (hα : 0 < α) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (hκ : 0 < κ) :
    ContDiffAt ℝ ∞ (fun k => radialRatio α L v (radialXi α L k)) κ := by
  have h₁ : ContDiffAt ℝ ∞ (fun k => (1 - v (radialXi α L k)) / (α * k)) κ :=
    (contDiffAt_const.sub (hv.contDiffAt.comp κ (contDiffAt_joined_radialXi hα hL hκ))).div
      (contDiffAt_const.mul contDiffAt_id) (mul_pos hα hκ).ne'
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hκ] with k hk
  rw [radialRatio, radialKappa_radialXi hα hL hk]

/-- (3.10) in the variable `x`: on `1/2 ≤ κ ≤ K` the derivatives of order at most `n` of `κ R_b - 1`
are at most a constant times `L K`. The constant depends on `n` only. -/
theorem exists_eventually_waveActualBase_jets (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α < 1 / 2 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v → ∀ z : InwardSpherePoint,
        1 / 2 ≤ waveActualKappa ε z → waveActualKappa ε z ≤ radialCut ε →
        WaveActualJet n (fun w => waveActualKappa ε w * waveActualBase α (ε ^ 2 * ℓ) v ε w - 1) z
          (C * (ε ^ 2 * ℓ * radialCut ε)) ∧
        ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (waveActualBase α (ε ^ 2 * ℓ) v ε) w := by
  choose c C hc hC h using fun j => eventually_radial_differentiated_polynomial j 0
  choose D hD hd using fun j => exists_abs_iteratedDeriv_seed_le_of_log_jets j
  let S := ∑ j ∈ Finset.range (n + 1), C j
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun j _ => hC j
  have hS (j : ℕ) (hj : j ≤ n) : C j ≤ S :=
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range_succ_iff.2 hj)
  let S' := ∑ j ∈ Finset.range (n + 1), D j
  have hS₀' : 0 ≤ S' := Finset.sum_nonneg fun j _ => hD j
  have hS' (j : ℕ) (hj : j ≤ n) : D j ≤ S' :=
    Finset.single_le_sum (fun i _ => hD i) (Finset.mem_range_succ_iff.2 hj)
  refine ⟨S' * S, mul_nonneg hS₀' hS₀, fun ℓ hℓ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset (Finset.range (n + 1))).2 fun j _ =>
      h j ℓ (1 / 2) hℓ (by norm_num),
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hb hε₂
  intro α hα hα₂ hround hlog v hv z hκ hκK
  have hε : 0 < ε := hε
  have hL : 0 < ε ^ 2 * ℓ := by positivity
  have hK : 0 < radialCut ε := radialCut_pos hε
  set κ := waveActualKappa ε z with hκz
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  let g : ℝ → ℝ := fun k => k * radialRatio α (ε ^ 2 * ℓ) v (radialXi α (ε ^ 2 * ℓ) k) - 1
  have hR (k : ℝ) (hk : 0 < k) := contDiffAt_ratio hα hL hv.smooth hk
  have hg (k : ℝ) (hk : 0 < k) : ContDiffAt ℝ ∞ g k := (contDiffAt_id.mul (hR k hk)).sub
    contDiffAt_const
  have hlogs (j : ℕ) (hj : j ≤ n) : |radialLogDeriv j g κ| ≤ S * (ε ^ 2 * ℓ * radialCut ε) := by
    have h₁ := (hb j (Finset.mem_range_succ_iff.2 hj) α hα hα₂ hround hlog v hv.smooth hv.equation
      hv.compare κ ⟨hκ, hκK.trans (by linarith only [hK])⟩).1
    have h₂ : (fun k => k * radialRatio α (ε ^ 2 * ℓ) v (radialXi α (ε ^ 2 * ℓ) k) -
        radialTaylorValue (c j) 0 (ε ^ 2 * ℓ * k)) = g := by
      funext k
      simp [radialTaylorValue, hc j, g]
    rw [h₂, zero_add, pow_one] at h₁
    exact h₁.trans (mul_le_mul (hS j hj) (mul_le_mul_of_nonneg_left hκK hL.le) (by positivity) hS₀)
  let T : InwardSpherePoint →L[ℝ] ℝ := ε • ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))
  have hT : ‖T‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_
    change ‖ε * w.1‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le w) hε.le
  have hTκ (w : InwardSpherePoint) : T w + 1 = waveActualKappa ε w := add_comm _ _
  have hcont : ContinuousAt (waveActualKappa ε) z :=
    (waveActualJet_kappa 0 (le_max_left _ |ε|) (le_max_right _ _)).contDiffAt.continuousAt
  have hpos : ∀ᶠ w in 𝓝 z, 0 < waveActualKappa ε w := hcont.eventually (Ioi_mem_nhds hκ₀)
  have hsm {f : ℝ → ℝ} (hf : ∀ k, 0 < k → ContDiffAt ℝ ∞ f k) :
      ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun w => f (waveActualKappa ε w)) w := by
    filter_upwards [hpos] with w hw
    have h₁ : ContDiff ℝ ∞ fun w => T w + 1 := T.contDiff.add contDiff_const
    exact ContDiffAt.comp w (g := f) (f := waveActualKappa ε) (hf _ hw)
      (h₁.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun w => (hTκ w).symm))
  refine ⟨⟨hsm hg, fun j hj => ?_⟩, hsm hR⟩
  have h₁ := WaveActualJet.norm_iteratedFDeriv_comp_le (f := g) (w := z) (T := T) (c := 1)
    (by rw [hTκ]; exact hg _ hκ₀) j
  have h₂ : (fun w => waveActualKappa ε w * waveActualBase α (ε ^ 2 * ℓ) v ε w - 1) =
      fun w => g (T w + 1) := funext fun w => by
    rw [hTκ]
    rfl
  rw [h₂]
  refine h₁.trans ?_
  rw [hTκ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h₃ := hd j (f := g) (κ := κ) (ε := ε) (B := S * (ε ^ 2 * ℓ * radialCut ε))
    (fun k hk => (hg k hk).contDiffWithinAt) hκ₀ hε.le
    ((le_of_lt hε₂).trans hκ) (by positivity) fun i hi => hlogs i (hi.trans hj)
  rw [abs_mul, abs_of_pos (pow_pos hε j)] at h₃
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT j)
    (norm_nonneg _)).trans (h₃.trans ?_)
  rw [mul_assoc S']
  exact mul_le_mul_of_nonneg_right (hS' j hj) (by positivity)

end NLW
