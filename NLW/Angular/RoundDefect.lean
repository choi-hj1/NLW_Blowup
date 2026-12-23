module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import NLW.Acoustic.NullCoordinates

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Derivative bounds for the round correction in projection charts -/

public section

open Filter
open scoped BigOperators ContDiff Topology

namespace NLW

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem norm_iteratedFDeriv_clm_le {P : E →L[ℝ] F} {x : E} {R : ℝ}
    (hR : 0 ≤ R) (hP : ‖P‖ ≤ R) (hx : ‖P x‖ ≤ R) (k : ℕ) :
    ‖iteratedFDeriv ℝ k P x‖ ≤ R := by
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ P = fun _ ↦ P := funext fun _ ↦ P.fderiv
    rw [h]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hP
    | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hR

private theorem norm_iteratedFDeriv_apply_clm_le {A : E → F →L[ℝ] G} {P : E →L[ℝ] F}
    {n : ℕ} {x : E} {M R : ℝ} {s : Set E}
    (hA : ContDiffOn ℝ n A s) (hs : IsOpen s) (hxs : x ∈ s) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hP : ‖P‖ ≤ R) (hx : ‖P x‖ ≤ R)
    (hbound : ∀ i ≤ n, ‖iteratedFDeriv ℝ i A x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y ↦ A y (P y)) x‖ ≤ (2 : ℝ) ^ n * M * R := by
  have h := norm_iteratedFDerivWithin_clm_apply hA P.contDiff.contDiffOn
    hs.uniqueDiffOn hxs le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hs hxs] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M * R := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound i hi') (Nat.cast_nonneg _))
        (norm_iteratedFDeriv_clm_le hR hP hx _) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hM)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      rfl

/-- The radial Hessian term and the first-order term in the round heat correction.
The linear map supplies the spatial direction and can leave time fixed. -/
@[expose] noncomputable def roundHeatDefect (J : ℝ) (P : E →L[ℝ] E) (V : E → F) (x : E) : F :=
  (1 / (4 * J ^ 2) : ℝ) •
    (iteratedFDeriv ℝ 2 V x ![P x, P x] + (2 : ℝ) • fderiv ℝ V x (P x))

/-- Differentiating the round correction costs at most two derivatives of the potential.
The radius bound controls the linear direction and its first derivative. -/
theorem norm_iteratedFDeriv_roundHeatDefect_le {J M R : ℝ} {n : ℕ} {x : E}
    {P : E →L[ℝ] E} {V : E → F} (hV : ContDiffAt ℝ (↑(n + 2) : ℕ∞ω) V x)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hP : ‖P‖ ≤ R) (hx : ‖P x‖ ≤ R)
    (hbound : ∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i V x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (roundHeatDefect J P V) x‖ ≤
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * M * R) * R + 2 * ((2 : ℝ) ^ n * M * R)) /
        (4 * J ^ 2) := by
  let A := fderiv ℝ V
  let B := fderiv ℝ A
  obtain ⟨s, hs, hxs, hVs⟩ := hV.contDiffOn' le_rfl (by
    intro he
    exact (ENat.natCast_ne_top (n + 2) (WithTop.coe_injective he)).elim)
  rw [Set.insert_eq_of_mem (Set.mem_univ x), Set.univ_inter] at hVs
  have hsn := hs.mem_nhds hxs
  have hA' : ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) A s :=
    hVs.fderiv_of_isOpen hs (by exact_mod_cast le_rfl)
  have hA : ContDiffOn ℝ (↑n : ℕ∞ω) A s := hA'.of_le (by exact_mod_cast Nat.le_succ n)
  have hB : ContDiffOn ℝ (↑n : ℕ∞ω) B s :=
    hA'.fderiv_of_isOpen hs (by exact_mod_cast le_rfl)
  have hfirst (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i A x‖ ≤ M := by
    dsimp only [A]
    rw [norm_iteratedFDeriv_fderiv]
    exact hbound _ (by omega)
  have hsecond (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i B x‖ ≤ M := by
    dsimp only [B, A]
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hbound _ (by omega)
  let g : E → F := fun y ↦ A y (P y)
  let H : E → E →L[ℝ] F := fun y ↦ B y (P y)
  let h : E → F := fun y ↦ H y (P y)
  have hg : ContDiffAt ℝ (↑n : ℕ∞ω) g x :=
    (hA.clm_apply P.contDiff.contDiffOn).contDiffAt hsn
  have hH : ContDiffOn ℝ (↑n : ℕ∞ω) H s := hB.clm_apply P.contDiff.contDiffOn
  have hh : ContDiffAt ℝ (↑n : ℕ∞ω) h x :=
    (hH.clm_apply P.contDiff.contDiffOn).contDiffAt hsn
  have hg_bound := norm_iteratedFDeriv_apply_clm_le hA hs hxs hM hR hP hx hfirst
  have hH_bound (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i H x‖ ≤ (2 : ℝ) ^ n * M * R :=
    (norm_iteratedFDeriv_apply_clm_le (hB.of_le (by exact_mod_cast hi)) hs hxs hM hR hP hx
      (fun j hj ↦ hsecond j (hj.trans hi))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hM) hR)
  have hh_bound := norm_iteratedFDeriv_apply_clm_le hH hs hxs
    (show 0 ≤ (2 : ℝ) ^ n * M * R by positivity) hR hP hx hH_bound
  have heq : roundHeatDefect J P V =
      fun y ↦ (1 / (4 * J ^ 2) : ℝ) • (h y + (2 : ℝ) • g y) := by
    funext y
    rw [roundHeatDefect, iteratedFDeriv_two_apply]
    rfl
  have hadd : iteratedFDeriv ℝ n (fun y ↦ h y + (2 : ℝ) • g y) x =
      iteratedFDeriv ℝ n h x + iteratedFDeriv ℝ n (fun y ↦ (2 : ℝ) • g y) x :=
    iteratedFDeriv_add_apply hh (hg.const_smul (2 : ℝ))
  rw [heq, iteratedFDeriv_const_smul_apply' (hh.add (hg.const_smul (2 : ℝ))),
    hadd,
    iteratedFDeriv_const_smul_apply' hg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 / (4 * J ^ 2) : ℝ))]
  simp only [div_eq_mul_inv, one_mul]
  rw [mul_comm ((4 * J ^ 2)⁻¹)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (norm_add_le _ _).trans (add_le_add hh_bound ?_)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using
    mul_le_mul_of_nonneg_left hg_bound (by norm_num : 0 ≤ (2 : ℝ))

/-- The round heat correction on a space-time chart, with the radial direction
acting only in space. -/
@[expose] noncomputable def chartRoundHeatDefect (J : ℝ) (V : ℝ × E → F) (z : ℝ × E) : F :=
  roundHeatDefect J ((ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)) V z

/-- On a time slice this is the explicit correction subtracted from a quarter
of the planar Laplacian in the round heat equation. -/
theorem chartRoundHeatDefect_apply {J t : ℝ} {w : E} {V : ℝ × E → F}
    (hV : ContDiffAt ℝ 2 V (t, w)) :
    chartRoundHeatDefect J V (t, w) =
      (1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
        (iteratedFDeriv ℝ 2 (fun z ↦ V (t, z)) w ![w, w] +
          (2 : ℝ) • fderiv ℝ (fun z ↦ V (t, z)) w w)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let U : ℝ × E → F := fun z ↦ V (z + (t, 0))
  have htranslate : (0, w) + (t, 0) = (t, w) := Prod.ext (zero_add _) (add_zero _)
  have hU : ContDiffAt ℝ 2 U (0, w) :=
    (htranslate.symm ▸ hV).comp (0, w) (contDiffAt_id.add contDiffAt_const)
  obtain ⟨s, hs, hws, hUs⟩ := hU.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ (0, w)), Set.univ_inter] at hUs
  have hpre : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hwpre : w ∈ L ⁻¹' s := hws
  have hslice : (fun z : E ↦ V (t, z)) = U ∘ L := by
    funext z
    change V (t, z) = V ((0, z) + (t, 0))
    rw [Prod.mk_add_mk, zero_add, add_zero]
  have hjets (i : ℕ) (hi : i ≤ 2) (v : Fin i → E) :
      iteratedFDeriv ℝ i (fun z ↦ V (t, z)) w v =
        iteratedFDeriv ℝ i V (t, w) (fun j ↦ (0, v j)) := by
    rw [hslice, ← iteratedFDerivWithin_of_isOpen i hpre hwpre,
      L.iteratedFDerivWithin_comp_right hUs hs.uniqueDiffOn hpre.uniqueDiffOn hwpre
        (by exact_mod_cast hi),
      iteratedFDerivWithin_of_isOpen i hs hwpre,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ i (fun z ↦ V (z + (t, 0))) (0, w) (fun j ↦ (0, v j)) = _
    rw [iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero]
  have hgrad := hjets 1 (by decide) (fun _ ↦ w)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at hgrad
  have hhess := hjets 2 le_rfl ![w, w]
  rw [chartRoundHeatDefect, roundHeatDefect, hgrad, hhess, smul_smul,
    show 1 / (4 * J ^ 2) = (1 / 4 : ℝ) * (J ^ 2)⁻¹ by rw [div_mul_eq_div_div, div_eq_mul_inv (1 / 4 : ℝ)]]
  congr 3
  funext i
  fin_cases i <;> rfl

/-- A joint derivative of order n, including time directions, on the chart
of radius 6D. The same estimate applies at every point with the stated
bounds on the potential's ambient derivatives. -/
theorem norm_iteratedFDeriv_chartRoundHeatDefect_le {J D M : ℝ}
    {n : ℕ} {z : ℝ × E} {V : ℝ × E → F}
    (hV : ContDiffAt ℝ (↑(n + 2) : ℕ∞ω) V z) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hz : ‖z.2‖ ≤ 6 * D) (hbound : ∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i V z‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (chartRoundHeatDefect J V) z‖ ≤
      ((2 : ℝ) ^ n * (2 ^ n + 2)) * M * (1 + 6 * D) ^ 2 / (4 * J ^ 2) := by
  let P := (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let R := 1 + 6 * D
  have hR : 1 ≤ R := by dsimp [R]; linarith only [hD]
  have hP : ‖P‖ ≤ R := by
    refine (ContinuousLinearMap.opNorm_le_bound P zero_le_one fun y ↦ ?_).trans hR
    change ‖((0 : ℝ), y.2)‖ ≤ 1 * ‖y‖
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul] using
      le_max_right ‖y.1‖ ‖y.2‖
  have hz' : ‖P z‖ ≤ R := by
    change ‖((0 : ℝ), z.2)‖ ≤ R
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
      hz.trans (le_add_of_nonneg_left zero_le_one : 6 * D ≤ R)
  refine (norm_iteratedFDeriv_roundHeatDefect_le hV hM (zero_le_one.trans hR)
    hP hz' hbound).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hsq : R ≤ R ^ 2 := by nlinarith only [hR, sq_nonneg (R - 1)]
  change _ ≤ (2 : ℝ) ^ n * (2 ^ n + 2) * M * R ^ 2
  calc
    (2 : ℝ) ^ n * (2 ^ n * M * R) * R + 2 * (2 ^ n * M * R) =
        (2 ^ n * 2 ^ n * M) * R ^ 2 + (2 * 2 ^ n * M) * R := by ring
    _ ≤ (2 ^ n * 2 ^ n * M) * R ^ 2 + (2 * 2 ^ n * M) * R ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsq (by positivity)) _
    _ = _ := by ring

/-- The coefficient of the round correction at the reference sphere radius
from the rounded radial scale is bounded by every fixed power of epsilon. -/
theorem eventually_inv_four_mul_nullSphereRadius_sq_le_pow {ℓ : ℝ}
    (hℓ : 0 < ℓ) (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2) ≤ ε ^ k := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < min 1 (1 / (4 * ℓ)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (by positivity)))
  filter_upwards [hpos, hsmall, eventually_rounded_radial_scale_le_pow hℓ 1,
    eventually_rounded_radial_scale_le_pow hℓ k] with ε hε hεsmall hα₁ hαk
  intro α hα hround
  let L := ε ^ 2 * ℓ
  let lam := α * L
  have hL : 0 < L := by dsimp only [L]; positivity
  have hlam : 0 < lam := mul_pos hα hL
  have hε₁ : ε ≤ 1 := hεsmall.le.trans (min_le_left _ _)
  have hαle : α ≤ 1 :=
    (by simpa only [pow_one] using hα₁ α hα hround : α ≤ ε).trans hε₁
  have hLle : 4 * L ≤ 1 := by
    have hε' : ε * (4 * ℓ) ≤ 1 :=
      (le_div_iff₀ (show 0 < 4 * ℓ by positivity)).mp (hεsmall.le.trans (min_le_right _ _))
    calc
      4 * L = ε * (ε * (4 * ℓ)) := by dsimp only [L]; ring
      _ ≤ 1 * 1 := mul_le_mul hε₁ hε' (by positivity) zero_le_one
      _ = 1 := one_mul _
  have hlamSmall : lam ≤ 1 / 4 :=
    (mul_le_of_le_one_left hL.le hαle).trans (by linarith only [hLle])
  have hden : 0 < (1 - lam) ^ 2 := pow_pos (by linarith only [hlamSmall]) _
  have heq : 1 / (4 * nullSphereRadius lam ^ 2) = lam / (1 - lam) ^ 2 := by
    rw [nullSphereRadius, div_pow, mul_pow, Real.sq_sqrt hlam.le]
    field_simp [hlam.ne', show 1 - lam ≠ 0 by linarith only [hlamSmall]]
    ring
  change 1 / (4 * nullSphereRadius lam ^ 2) ≤ ε ^ k
  rw [heq]
  refine (show lam / (1 - lam) ^ 2 ≤ α from (div_le_iff₀ hden).2 ?_).trans
    (hαk α hα hround)
  apply mul_le_mul_of_nonneg_left _ hα.le
  have hbase : (1 / 2 : ℝ) ≤ 1 - lam := by linarith only [hlamSmall]
  calc
    L ≤ (1 / 2 : ℝ) ^ 2 := by linarith only [hLle]
    _ ≤ (1 - lam) ^ 2 := pow_le_pow_left₀ (by norm_num) hbase 2

/-- At large reciprocal scale S, the correction on the radius-6D chart is
bounded by any fixed inverse power of S, even when D and the potential's
joint derivative bounds grow polynomially. The rounding condition is the
one for epsilon equal to the reciprocal of S. -/
theorem eventually_norm_iteratedFDeriv_chartRoundHeatDefect_le_inv_pow
    {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C) (n k d m : ℕ) :
    ∀ᶠ S : ℝ in atTop, ∀ (α D : ℝ) (V : ℝ × E → F) (z : ℝ × E),
      0 < α → |1 / α - (S⁻¹) ^ 2 * ℓ * Real.exp S| ≤ 1 / 2 →
      0 ≤ D → D ≤ S ^ d → ‖z.2‖ ≤ 6 * D →
      ContDiffAt ℝ (↑(n + 2) : ℕ∞ω) V z →
      (∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i V z‖ ≤ C * S ^ m) →
      ‖iteratedFDeriv ℝ n (chartRoundHeatDefect (nullSphereRadius (α * ((S⁻¹) ^ 2 * ℓ))) V) z‖ ≤
        (49 * ((2 : ℝ) ^ n * (2 ^ n + 2)) * C) / S ^ k := by
  have hscalar := tendsto_inv_atTop_nhdsGT_zero.eventually
    (eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ (m + (d + d) + k))
  filter_upwards [hscalar, eventually_ge_atTop (1 : ℝ)] with S hS hS₁
  intro α D V z hα hround hD hDS hz hV hbound
  have hS₀ : 0 < S := zero_lt_one.trans_le hS₁
  let J := nullSphereRadius (α * ((S⁻¹) ^ 2 * ℓ))
  let K : ℝ := (2 : ℝ) ^ n * (2 ^ n + 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hscale : 1 / (4 * J ^ 2) ≤ (S⁻¹) ^ (m + (d + d) + k) :=
    hS α hα (by simpa only [one_div, inv_inv] using hround)
  have hD₁ : 1 + 6 * D ≤ 7 * S ^ d := by
    linarith only [hDS, one_le_pow₀ hS₁ (n := d)]
  have hD₂ : (1 + 6 * D) ^ 2 ≤ 49 * (S ^ d * S ^ d) := by
    calc
      _ ≤ (7 * S ^ d) ^ 2 := pow_le_pow_left₀ (by positivity) hD₁ 2
      _ = _ := by ring
  calc
    _ ≤ K * (C * S ^ m) * (1 + 6 * D) ^ 2 / (4 * J ^ 2) :=
      norm_iteratedFDeriv_chartRoundHeatDefect_le hV hD (by positivity) hz hbound
    _ = K * (C * S ^ m) * (1 + 6 * D) ^ 2 * (1 / (4 * J ^ 2)) := by
      rw [div_eq_mul_inv, one_div]
    _ ≤ K * (C * S ^ m) * (49 * (S ^ d * S ^ d)) * (S⁻¹) ^ (m + (d + d) + k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD₂ (by positivity)) hscale (by positivity)
        (by positivity)
    _ = _ := by
      simp only [pow_add, inv_pow]
      field_simp [hS₀.ne']
      ring

end NLW
