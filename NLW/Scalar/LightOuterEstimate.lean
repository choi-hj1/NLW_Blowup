module

public import NLW.Acoustic.PhaseGraphMetric
public import NLW.Scalar.HighLightQuotient
import NLW.Scalar.LightAngular
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outer light-ray magnitude bounds

The angular error in the null derivative is controlled by the same nonnegative
gradient-square term that enters the physical Lorentz square.
-/

public section

open Filter InnerProductSpace
open scoped ContDiff Topology

namespace NLW

/-- Relative bounds for the Lorentz numerator with both graph corrections included. -/
theorem outer_light_metric_numerator_bounds {α κ R D : ℝ}
    (hR : 0 < R) (hκ : |α * κ * R| ≤ 1 / 2) (hD₀ : 0 ≤ D) (hD : D ≤ R / 16) :
    R ≤ 2 * R - α * κ * R ^ 2 - D ∧ 2 * R - α * κ * R ^ 2 - D ≤ 3 * R := by
  obtain ⟨hκlo, hκhi⟩ := abs_le.mp hκ
  have hlo := mul_le_mul_of_nonneg_right hκlo hR.le
  have hhi := mul_le_mul_of_nonneg_right hκhi hR.le
  constructor <;> nlinarith only [hlo, hhi, hD₀, hD, hR]

private theorem outer_light_null_numerator_bounds {α κ R L z B E : ℝ}
    (hL : 0 < L) (hR : 8 * L ≤ R) (hz₀ : 0 ≤ z) (hz₂ : z ≤ 2)
    (hκ : |α * κ * R| ≤ 1 / 2) (hE : |E| ≤ B * Real.sqrt z)
    (hB : L * B ^ 2 ≤ R / 8) :
    1 / 4 + R * z / (4 * L) ≤ (2 - z) * (1 - α * κ * R / 2) + R * z / (2 * L) + E ∧
      (2 - z) * (1 - α * κ * R / 2) + R * z / (2 * L) + E ≤ 4 + R * z / L := by
  have hR₀ : 0 < R := by linarith only [hR, hL]
  have herr : |E| ≤ R * z / (8 * L) + 1 / 4 := calc
    _ ≤ B * Real.sqrt z := hE
    _ ≤ (R / 8) * z / L + L * B ^ 2 / (4 * (R / 8)) :=
      mul_sqrt_le_weighted_add_sq hz₀ (by linarith only [hR₀]) hL
    _ ≤ R * z / (8 * L) + 1 / 4 := by
      have h := (div_le_iff₀ (show 0 < 4 * (R / 8) by positivity)).2
        (show L * B ^ 2 ≤ (1 / 4) * (4 * (R / 8)) by linarith only [hB])
      linarith only [h, show (R / 8) * z / L = R * z / (8 * L) by ring]
  obtain ⟨hκlo, hκhi⟩ := abs_le.mp hκ
  obtain ⟨hElo, hEhi⟩ := abs_le.mp herr
  have hradlo := mul_le_mul_of_nonneg_left
    (show 3 / 4 ≤ 1 - α * κ * R / 2 by linarith only [hκhi]) (sub_nonneg.mpr hz₂)
  have hradhi : (2 - z) * (1 - α * κ * R / 2) ≤ 5 / 2 := calc
    _ ≤ (2 - z) * (5 / 4) := mul_le_mul_of_nonneg_left
      (by linarith only [hκlo]) (sub_nonneg.mpr hz₂)
    _ ≤ 5 / 2 := by linarith only [hz₀]
  have hzle : 2 * z ≤ R * z / (4 * L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (8 * L) * z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR hz₀
  have hd₁ : R * z / (2 * L) = 2 * (R * z / (4 * L)) := by ring
  have hd₂ : R * z / L = 4 * (R * z / (4 * L)) := by ring
  have hd₃ : R * z / (4 * L) = 2 * (R * z / (8 * L)) := by ring

  constructor
  · linarith only [hradlo, hElo, hzle, hz₀, hd₁, hd₃]
  · linarith only [hradhi, hEhi, hzle, hz₀, hd₁, hd₂, hd₃]

private theorem outer_light_scaled_quotient_bounds {R L u z H n W c C : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hu : 0 < u) (hz : 0 ≤ z)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 1 ≤ C)
    (hRlo : c ≤ R * u) (hRhi : R * u ≤ C)
    (hHlo : R ≤ H) (hHhi : H ≤ 3 * R)
    (hnlo : 1 / 4 + R * z / (4 * L) ≤ n) (hnhi : n ≤ 4 + R * z / L)
    (hWlo : 1 / 2 ≤ W) (hWhi : W ≤ 8) :
    (z + L * u) / (24 * C) ≤ W * (L * n / H) ∧
      W * (L * n / H) ≤ (32 / c) * (z + L * u) := by
  have hH := hR.trans_le hHlo
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hnlo
  have hC₀ : 0 < C := by linarith only [hC]
  have hbaseLo : (L * u + z) * R / (4 * C) ≤ L * n := calc
    _ ≤ (L + R * z) / 4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      have h₁ := mul_le_mul_of_nonneg_left hRhi hL.le
      have h₂ := mul_le_mul_of_nonneg_right hC (mul_nonneg hR.le hz)
      nlinarith only [h₁, h₂]
    _ = L * (1 / 4 + R * z / (4 * L)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hnlo hL.le
  have hbaseHi : L * n ≤ (4 / c) * (L * u + z) * R := calc
    _ ≤ L * (4 + R * z / L) := mul_le_mul_of_nonneg_left hnhi hL.le
    _ = 4 * L + R * z := by field_simp
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).mpr
      have h₁ := mul_le_mul_of_nonneg_left hRlo (show 0 ≤ 4 * L by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hc₁ (mul_nonneg hR.le hz)
      nlinarith only [h₁, h₂, mul_nonneg (show 0 ≤ 3 * R by positivity) hz]
  have hquotLo : (z + L * u) / (12 * C) ≤ L * n / H := by
    apply (div_le_div_iff₀ (by positivity) hH).mpr
    calc
      _ ≤ (z + L * u) * (3 * R) :=
        mul_le_mul_of_nonneg_left hHhi (by positivity)
      _ = ((L * u + z) * R / (4 * C)) * (12 * C) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbaseLo (by positivity)
  have hquotHi : L * n / H ≤ (4 / c) * (z + L * u) := by
    apply (div_le_iff₀ hH).mpr
    calc
      _ ≤ (4 / c) * (L * u + z) * R := hbaseHi
      _ = (4 / c) * (z + L * u) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHlo (by positivity)
  constructor
  · calc
      _ = (1 / 2) * ((z + L * u) / (12 * C)) := by ring
      _ ≤ (1 / 2) * (L * n / H) := mul_le_mul_of_nonneg_left hquotLo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hWlo (by positivity)
  · calc
      _ ≤ 8 * (L * n / H) := mul_le_mul_of_nonneg_right hWhi (by positivity)
      _ ≤ 8 * ((4 / c) * (z + L * u)) :=
        mul_le_mul_of_nonneg_left hquotHi (by norm_num)
      _ = _ := by ring

private theorem fderiv_apply_light_direction {f : ℝ → Space → ℝ} {t : ℝ} {x e : Space}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    fderiv ℝ (Function.uncurry f) (t, x) (1, -e) =
      deriv (f · x) t - inner ℝ e (gradient (f t) x) := by
  have ht : HasDerivAt (fun s : ℝ => (s, x)) ((1, 0) : ℝ × Space) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have htime := hf.hasFDerivAt.comp_hasDerivAt t ht
  have hspace := hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hs : inner ℝ e (gradient (f t) x) =
      fderiv ℝ (Function.uncurry f) (t, x) (0, e) := by
    rw [real_inner_comm, inner_gradient_left]
    exact DFunLike.congr_fun hspace.fderiv e
  have ht_eq : deriv (f · x) t = fderiv ℝ (Function.uncurry f) (t, x) (1, 0) := htime.deriv
  rw [ht_eq, hs,
    show ((1, -e) : ℝ × Space) = (1, 0) - (0, e) by simp, map_sub]

/-- The rescaled physical null derivative is the radial contribution plus the
signed pairing with the angular graph gradient. -/
theorem outer_light_graph_null_derivative {α L T : ℝ} {x e : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let y := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (y.1, y.2, (sphereNormalize x : Space)))
    (hG : let y := nullPlaneCoords (α * L) T ‖x‖
      let p := (y.1, y.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a p, p.2))
    (hw : let y := nullPlaneCoords (α * L) T ‖x‖
      let p := (y.1, y.2, (sphereNormalize x : Space))
      phaseGraphSlope α G (a p, p.2) ≠ 0)
    (hgraph : let y := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ p in 𝓝 (y.1, y.2, (sphereNormalize x : Space)), a p + α * G (a p, p.2) = p.1) :
    let q := T + ‖x‖
    let y := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let p := (y.1, y.2, (ang : Space))
    let w := phaseGraphSlope α G (a p, p.2)
    let R := phaseGraphRadial G (a p, p.2)
    let J := nullSphereRadius (α * L)
    let z := 1 - inner ℝ e (ang : Space)
    let f := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    w * q * (deriv (f · x) (-T) - inner ℝ e (gradient (f (-T)) x)) =
      (2 - z) * (1 - α * y.2 * R / 2) + R * z / (2 * L) +
        (α * q * J / ‖x‖) * inner ℝ e (phaseGraphAngularGradient J G (a p) y.2 ang) := by
  let q := T + ‖x‖
  let y := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let p := (y.1, y.2, (ang : Space))
  let w := phaseGraphSlope α G (a p, p.2)
  let R := phaseGraphRadial G (a p, p.2)
  let J := nullSphereRadius (α * L)
  let z := 1 - inner ℝ e (ang : Space)
  let f := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
  have hLam := mul_pos hα hL
  have hJ := nullSphereRadius_pos hLam hLam₁
  have hr := norm_pos_iff.mpr hx
  let line (s : ℝ) := x + s • (-e)
  have hline : HasDerivAt line (-e) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (-e)).const_add x
  have hline₀ : line 0 = x := by simp [line]
  have hnorm' : HasDerivAt (fun s => ‖line s‖) (z - 1) 0 := by
    have hbase : HasFDerivAt (fun v : Space => ‖v‖)
        (innerSL ℝ (ang : Space)) (line 0) := hline₀.symm ▸ hasFDerivAt_norm_eq_innerSL_sphereNormalize hx
    have hvalue : innerSL ℝ (ang : Space) (-e) = z - 1 := by
      rw [innerSL_apply_apply, inner_neg_right, real_inner_comm e (ang : Space)]
      dsimp only [z]
      ring
    have hd := hbase.comp_hasDerivAt 0 hline
    rw [hvalue] at hd
    exact hd
  have ht : HasDerivAt (fun s : ℝ => T - s) (-1) 0 := by
    simpa only [neg_zero, zero_sub] using (hasDerivAt_id' (0 : ℝ)).const_sub T
  have hq' : HasDerivAt (fun s => (T - s) + ‖line s‖) (z - 2) 0 := by
    convert ht.add hnorm' using 1; ring
  have hnum : HasDerivAt (fun s => (T - s) - ‖line s‖) (-z) 0 := by
    convert ht.sub hnorm' using 1; ring
  have hlog : HasDerivAt (fun s => -Real.log ((T - s) + ‖line s‖)) ((2 - z) / q) 0 := by
    have hq₀ : T - 0 + ‖line 0‖ = q := by rw [hline₀, sub_zero]
    convert (hq'.log (hq₀.trans_ne hq.ne')).fun_neg using 1
    rw [hq₀]
    ring
  have hk : HasDerivAt (fun s => (nullPlaneCoords (α * L) (T - s) ‖line s‖).2)
      (-z / (α * L * q) + y.2 * (2 - z) / q) 0 := by
    have hq₀ : T - 0 + ‖line 0‖ = q := by rw [hline₀, sub_zero]
    convert hnum.fun_div (hq'.const_mul (α * L)) (mul_ne_zero hLam.ne' (hq₀.trans_ne hq.ne'))
      using 1
    · rfl
    rw [hq₀, hline₀, sub_zero]
    change _ = (-z * (α * L * q) - (T - ‖x‖) * (α * L * (z - 2))) / (α * L * q) ^ 2
    have hy : y.2 = (T - ‖x‖) / (α * L * q) := rfl
    rw [hy]
    field_simp [hα.ne', hL.ne', hq.ne']; ring
  let projection := ContinuousLinearMap.id ℝ Space - (innerSL ℝ (ang : Space)).smulRight (ang : Space)
  have hangBase : HasFDerivAt (fun v : Space => (sphereNormalize v : Space))
      (‖x‖⁻¹ • projection) (line 0) := hline₀.symm ▸ hasFDerivAt_sphereNormalize hx
  have hang := hangBase.comp_hasDerivAt 0 hline
  have hchart : HasDerivAt (fun s => ((nullPlaneCoords (α * L) (T - s) ‖line s‖).1,
      (nullPlaneCoords (α * L) (T - s) ‖line s‖).2, (sphereNormalize (line s) : Space)))
      ((2 - z) / q, -z / (α * L * q) + y.2 * (2 - z) / q, (‖x‖⁻¹ • projection) (-e)) 0 :=
    hlog.prodMk (hk.prodMk hang)
  have hchart₀ : ((nullPlaneCoords (α * L) (T - 0) ‖line 0‖).1,
      (nullPlaneCoords (α * L) (T - 0) ‖line 0‖).2, (sphereNormalize (line 0) : Space)) = p := by
    rw [hline₀, sub_zero]
  have hh : HasFDerivAt a (fderiv ℝ a p) p := ha.differentiableAt_one.hasFDerivAt
  have hh' : HasFDerivAt a (fderiv ℝ a p)
      ((nullPlaneCoords (α * L) (T - 0) ‖line 0‖).1,
        (nullPlaneCoords (α * L) (T - 0) ‖line 0‖).2, (sphereNormalize (line 0) : Space)) := by
    rw [hchart₀]
    exact hh
  have hcomp := hh'.comp_hasDerivAt (0 : ℝ) hchart
  have hphys := (contDiffAt_nullPullback hLam.ne' hq hx
    (contDiffAt_phaseGraphChartProfile ha contDiffAt_fst)).differentiableAt_one
  have hphysLine : HasDerivAt (fun s : ℝ => (-T + s, line s)) ((1, -e) : ℝ × Space) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add (-T)).prodMk hline
  have hbase : (-T + 0, line 0) = (-T, x) := by rw [hline₀, add_zero]
  have hphys' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (-T, x))
      (-T + 0, line 0) := by
    rw [hbase]
    exact hphys.hasFDerivAt
  have hphysComp := hphys'.comp_hasDerivAt (0 : ℝ) hphysLine
  have heq : fderiv ℝ (Function.uncurry f) (-T, x) (1, -e) =
      fderiv ℝ a p ((2 - z) / q, -z / (α * L * q) + y.2 * (2 - z) / q,
        (‖x‖⁻¹ • projection) (-e)) := by
    rw [← hphysComp.deriv, ← hcomp.deriv]
    congr 1
    ext s
    have ht' : -(-T + s) = T - s := by ring
    change a ((nullPlaneCoords (α * L) (-(-T + s)) ‖line s‖).1,
      (nullPlaneCoords (α * L) (-(-T + s)) ‖line s‖).2, (sphereNormalize (line s) : Space)) = _
    rw [ht']
    rfl
  change w * q * (deriv (f · x) (-T) - inner ℝ e (gradient (f (-T)) x)) = _
  rw [← fderiv_apply_light_direction hphys, heq,
    fderiv_phase_graph_inverse_apply ha.differentiableAt_one hG hw hgraph]
  let d := -z / (α * L * q) + y.2 * (2 - z) / q
  have hsplit : ((0, d, (‖x‖⁻¹ • projection) (-e)) : ℝ × ℝ × Space) =
      d • ((0, 1, 0) : ℝ × ℝ × Space) + (-‖x‖⁻¹) • (0, 0, projection e) := by
    simp [map_neg]
  have hangular : fderiv ℝ G (a p, p.2) (0, 0, projection e) =
      J * inner ℝ e (phaseGraphAngularGradient J G (a p) y.2 ang) := by
    have hp : projection e = e - inner ℝ (ang : Space) e • (ang : Space) := rfl
    have hGa : DifferentiableAt ℝ G (a p, y.2, (ang : Space)) := hG
    rw [hp, ← real_inner_comm e (phaseGraphAngularGradient J G (a p) y.2 ang),
      inner_phaseGraphAngularGradient J hGa, ← mul_assoc,
      mul_inv_cancel₀ hJ.ne', one_mul]
  change w * q * (((2 - z) / q - α *
    fderiv ℝ G (a p, p.2) (0, d, (‖x‖⁻¹ • projection) (-e))) / w) = _
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hangular]
  have hR : R = 2 * fderiv ℝ G (a p, p.2) (0, 1, 0) := rfl
  change _ = (2 - z) * (1 - α * y.2 * R / 2) + R * z / (2 * L) +
    (α * q * J / ‖x‖) * inner ℝ e (phaseGraphAngularGradient J G (a p) y.2 ang)
  rw [hR]
  dsimp only [d]
  have hw' : w ≠ 0 := hw
  have hqpos : 0 < q := hq
  field_simp [hw', hqpos.ne', hα.ne', hL.ne', hr.ne']; ring

/-- The normalized physical light magnitude is comparable to `z + L * (1 + max κ 0)`.
The constants use only the numerical radial comparison constants `c` and `C`.
The angular hypothesis bounds the actual gradient-square correction in the Lorentz numerator. -/
theorem outer_light_graph_magnitude_bounds {α L T c C δ N : ℝ} {x e : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hT : 0 < T) (hx : x ≠ 0)
    (he : ‖e‖ = 1) (hN : 0 < N) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 1 ≤ C)
    (ha : let y := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (y.1, y.2, (sphereNormalize x : Space)))
    (hG : let y := nullPlaneCoords (α * L) T ‖x‖
      let p := (y.1, y.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a p, p.2))
    (hgraph : let y := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ p in 𝓝 (y.1, y.2, (sphereNormalize x : Space)), a p + α * G (a p, p.2) = p.1)
    (hscale : let κ := (nullPlaneCoords (α * L) T ‖x‖).2
      8 * L * (1 + max κ 0) ≤ c)
    (hcoeff : let y := nullPlaneCoords (α * L) T ‖x‖
      let ang := sphereNormalize x
      let p := (y.1, y.2, (ang : Space))
      let w := phaseGraphSlope α G (a p, p.2)
      let R := phaseGraphRadial G (a p, p.2)
      let u := 1 + max y.2 0
      let J := nullSphereRadius (α * L)
      1 / 2 ≤ w ∧ w ≤ 2 ∧ c ≤ R * u ∧ R * u ≤ C ∧ |α * y.2 * R| ≤ 1 / 2 ∧
        α * nullAngularCoefficient (α * L) y.2 *
          ‖phaseGraphAngularGradient J G (a p) y.2 ang‖ ^ 2 ≤ R / 16) :
    let y := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let p := (y.1, y.2, (ang : Space))
    let u := 1 + max y.2 0
    let z := 1 - inner ℝ e (ang : Space)
    let f := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let k := highLightMagnitude δ (a p) N (deriv (f · x) (-T)) e (gradient (f (-T)) x)
    (z + L * u) / (24 * C) ≤ k / (Real.exp (-δ * a p) * N * T) ∧
      k / (Real.exp (-δ * a p) * N * T) ≤ (32 / c) * (z + L * u) := by
  let q := T + ‖x‖
  let y := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let p := (y.1, y.2, (ang : Space))
  let w := phaseGraphSlope α G (a p, p.2)
  let R := phaseGraphRadial G (a p, p.2)
  let J := nullSphereRadius (α * L)
  let X := phaseGraphAngularGradient J G (a p) y.2 ang
  let H := phaseGraphMetricNumerator α L G (a p) y.2 ang
  let u := 1 + max y.2 0
  let z := 1 - inner ℝ e (ang : Space)
  let f := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
  let n := w * q * (deriv (f · x) (-T) - inner ℝ e (gradient (f (-T)) x))
  let D := α * nullAngularCoefficient (α * L) y.2 * ‖X‖ ^ 2
  have hLam := mul_pos hα hL
  have hq : 0 < q := add_pos_of_pos_of_nonneg hT (norm_nonneg _)
  have hr := norm_pos_iff.mpr hx
  have hJ : 0 < J := nullSphereRadius_pos hLam hLam₁
  obtain ⟨hwlo, hwhi, hRlo, hRhi, hκ, hD⟩ :
      1 / 2 ≤ w ∧ w ≤ 2 ∧ c ≤ R * u ∧ R * u ≤ C ∧ |α * y.2 * R| ≤ 1 / 2 ∧
        D ≤ R / 16 := hcoeff
  have hw : 0 < w := lt_of_lt_of_le (by norm_num) hwlo
  have hu : 0 < u := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  have hRL : 8 * L ≤ R :=
    le_of_mul_le_mul_right ((show 8 * L * u ≤ c from hscale).trans hRlo) hu
  have hR : 0 < R := by linarith only [hRL, hL]
  have hD₀ : 0 ≤ D := by
    dsimp only [D, nullAngularCoefficient]
    positivity
  have hHdef : H = 2 * R - α * y.2 * R ^ 2 - D := rfl
  have ⟨hHlo, hHhi⟩ : R ≤ H ∧ H ≤ 3 * R := by
    rw [hHdef]
    exact outer_light_metric_numerator_bounds hR hκ hD₀ hD
  have hH : 0 < H := hR.trans_le hHlo
  have hang : ‖(ang : Space)‖ = 1 := norm_sphereNormalize x
  have hinner : |inner ℝ e (ang : Space)| ≤ 1 := by
    simpa only [he, hang, mul_one] using abs_real_inner_le_norm e (ang : Space)
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp hinner
  have hz₀ : 0 ≤ z := sub_nonneg.mpr hzhi
  have hz₂ : z ≤ 2 := by
    change 1 - inner ℝ e (ang : Space) ≤ 2
    linarith only [hzlo]
  let B := (α * q * J / ‖x‖) * ‖X‖ * Real.sqrt 2
  have htan : inner ℝ (ang : Space) X = 0 := by
    rw [real_inner_comm X (ang : Space)]
    change inner ℝ (J⁻¹ • sphericalGradientAt (fun v => G (a p, y.2, v)) ang)
      (ang : Space) = 0
    rw [real_inner_smul_left, inner_sphericalGradientAt_self, mul_zero]
  have hE : |(α * q * J / ‖x‖) * inner ℝ e X| ≤ B * Real.sqrt z := by
    have h := abs_inner_le_sqrt_two_mul_angular_deficit he hang htan
    change |inner ℝ e X| ≤ Real.sqrt (2 * z) * ‖X‖ at h
    rw [abs_mul, abs_of_nonneg (show 0 ≤ α * q * J / ‖x‖ by positivity)]
    calc
      _ ≤ (α * q * J / ‖x‖) * (Real.sqrt (2 * z) * ‖X‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = B * Real.sqrt z := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        dsimp only [B]
        ring
  have hB : L * B ^ 2 ≤ R / 8 := by
    have hb : (α * L) * q ^ 2 * (J ^ 2 / ‖x‖ ^ 2) =
        nullAngularCoefficient (α * L) y.2 := null_angular_scale hLam hq.ne' hr.ne'
    have hsq : L * B ^ 2 = 2 * D := by
      dsimp only [B, D]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hb]
      ring
    linarith only [hsq, hD]
  have hn : n = (2 - z) * (1 - α * y.2 * R / 2) + R * z / (2 * L) +
      (α * q * J / ‖x‖) * inner ℝ e X :=
    outer_light_graph_null_derivative hα hL hLam₁ hq hx ha hG hw.ne' hgraph
  have ⟨hnlo, hnhi⟩ : 1 / 4 + R * z / (4 * L) ≤ n ∧ n ≤ 4 + R * z / L := by
    rw [hn]
    exact outer_light_null_numerator_bounds hL hRL hz₀ hz₂ hκ hE hB
  have hNullRadial : |α * L * y.2| ≤ 1 / 2 := by
    have hLR : L ≤ R := by linarith only [hRL, hL]
    calc
      _ = |α * y.2| * L := by
        rw [show α * L * y.2 = (α * y.2) * L by ring, abs_mul, abs_of_pos hL]
      _ ≤ |α * y.2| * R := mul_le_mul_of_nonneg_left hLR (abs_nonneg _)
      _ = |α * y.2 * R| := by rw [abs_mul (α * y.2) R, abs_of_pos hR]
      _ ≤ _ := hκ
  have hqT : q * (1 + α * L * y.2) = 2 * T := by
    have h := (eq_div_iff hq.ne').mp (one_sub_mul_nullPlaneCoords_snd hLam.ne' hq.ne')
    change (1 - α * L * y.2) * q = 2 * ‖x‖ at h
    calc
      _ = 2 * q - (1 - α * L * y.2) * q := by ring
      _ = _ := by rw [h]; dsimp only [q]; ring
  have hqlo : T ≤ q := le_add_of_nonneg_right (norm_nonneg _)
  have hqhi : q ≤ 4 * T := by
    have h := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 + α * L * y.2 by
      linarith only [(abs_le.mp hNullRadial).1]) hq.le
    linarith only [h, hqT]
  have hWlo : 1 / 2 ≤ w * q / T := by
    apply (le_div_iff₀ hT).mpr
    exact (mul_le_mul_of_nonneg_left hqlo (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hwlo hq.le)
  have hWhi : w * q / T ≤ 8 := by
    apply (div_le_iff₀ hT).mpr
    calc
      _ ≤ 2 * q := mul_le_mul_of_nonneg_right hwhi hq.le
      _ ≤ 2 * (4 * T) := mul_le_mul_of_nonneg_left hqhi (by norm_num)
      _ = _ := by ring
  have ⟨hlo, hhi⟩ :=
    outer_light_scaled_quotient_bounds hR hL hu hz₀ hc hc₁ hC hRlo hRhi
      hHlo hHhi hnlo hnhi hWlo hWhi
  let b := deriv (f · x) (-T)
  let g := gradient (f (-T)) x
  have hmetric : b ^ 2 - ‖g‖ ^ 2 = H / (L * q ^ 2 * w ^ 2) :=
    (phaseGraph_lorentzSquare hα hL hLam₁ hq hx ha hG hw.ne' hgraph).1
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hnlo
  have hdiff : 0 < b - inner ℝ e g := pos_of_mul_pos_right hnpos (mul_pos hw hq).le
  have hnorm : highLightMagnitude δ (a p) N b e g / (Real.exp (-δ * a p) * N * T) =
      (w * q / T) * (L * n / H) := by
    rw [highLightMagnitude, highLightQuotient, hmetric, abs_of_pos hdiff]
    change _ = (w * q / T) * (L * (w * q * (b - inner ℝ e g)) / H)
    field_simp [(Real.exp_pos _).ne', hN.ne', hT.ne', hw.ne', hq.ne', hL.ne', hH.ne']
  change (z + L * u) / (24 * C) ≤
      highLightMagnitude δ (a p) N b e g / (Real.exp (-δ * a p) * N * T) ∧
    highLightMagnitude δ (a p) N b e g / (Real.exp (-δ * a p) * N * T) ≤ (32 / c) * (z + L * u)
  rw [hnorm]
  exact ⟨hlo, hhi⟩

end NLW
