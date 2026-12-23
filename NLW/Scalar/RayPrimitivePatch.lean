module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import NLW.Scalar.CorePrimitive
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cutoff interpolation of the ray primitive

On the fixed radial overlap, matching the core primitive to the radial reference
bounds its difference from the outer coordinate. The product rule gives the
cost of interpolation and preserves the signed control inequality.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Matching the core primitive to the radial reference `2 (ξ - g_b)` at one point
of a fixed interval gives the quadratic mismatch with `r = 2 (ξ - g)` throughout
the interval, including the graph error. -/
theorem abs_core_primitive_sub_outer_le
    {F G vb : ℝ → ℝ} {a b x₀ B α e₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hmatch : F x₀ = G x₀)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F ((1 - vb x ^ 2) / vb x) (Icc a b) x)
    (hG : ∀ x ∈ Icc a b, HasDerivWithinAt G (2 * (1 - vb x)) (Icc a b) x)
    (hvb : ∀ x ∈ Icc a b, 1 / 2 ≤ vb x)
    (hclose : ∀ x ∈ Icc a b, |1 - vb x| ≤ B * α)
    {x r : ℝ} (hx : x ∈ Icc a b) (hr : |G x - r| ≤ 2 * e₀) :
    |F x - r| ≤ (2 * B ^ 2 * (b - a) + 2) * (α ^ 2 + e₀) := by
  have hlength : 0 ≤ b - a := sub_nonneg.mpr (hx₀.1.trans hx₀.2)
  have he₀ : 0 ≤ e₀ := by linarith only [abs_nonneg (G x - r), hr]
  calc
    |F x - r| ≤ |F x - G x| + |G x - r| := abs_sub_le _ _ _
    _ ≤ (2 * B ^ 2 * α ^ 2) * (b - a) + 2 * e₀ :=
      add_le_add (abs_core_primitive_sub_le_mul_length hx₀ hmatch hF hG hvb hclose x hx) hr
    _ ≤ _ := by
      have hcross := mul_nonneg (mul_nonneg (sq_nonneg B) hlength) he₀
      nlinarith only [hcross, sq_nonneg α]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cutoff equals one on the core side and zero on the outer side. -/
@[expose] noncomputable def rayPrimitivePatch (χ F r : E → ℝ) (q : E) : ℝ :=
  χ q * F q + (1 - χ q) * r q

/-- The vector-field derivative consists of the weighted side derivatives and
the cutoff derivative times the mismatch of the primitive values. -/
theorem fderiv_rayPrimitivePatch_apply {χ F r : E → ℝ} {q Z : E}
    (hχ : DifferentiableAt ℝ χ q) (hF : DifferentiableAt ℝ F q)
    (hr : DifferentiableAt ℝ r q) :
    fderiv ℝ (rayPrimitivePatch χ F r) q Z =
      χ q * fderiv ℝ F q Z + (1 - χ q) * fderiv ℝ r q Z +
        fderiv ℝ χ q Z * (F q - r q) := by
  have hχc := (hasFDerivAt_const (1 : ℝ) q).fun_sub hχ.hasFDerivAt
  have hd := (hχ.hasFDerivAt.mul hF.hasFDerivAt).fun_add (hχc.mul hr.hasFDerivAt)
  change HasFDerivAt (rayPrimitivePatch χ F r) _ q at hd
  rw [hd.fderiv]
  simp
  ring

/-- The interpolation error relative to the interpolated cosine, including the
conversion from the core cosine divided by the reference speed to the core
cosine. The two side errors are bounds for the core and outer equations after
adding the control. -/
@[expose] noncomputable def rayPrimitivePatchError
    (Cχ Cm B α e₀ Ecore Eouter : ℝ) : ℝ :=
  Ecore + Eouter + 2 * B * α + (Cχ / α) * (Cm * (α ^ 2 + e₀))

/-- Uniform derivative error at a point of the overlap, using the actual
vector-field direction for the cutoff and both primitives. -/
theorem abs_fderiv_rayPrimitivePatch_add_control_sub_le
    {χ F r : E → ℝ} {q Z : E} {v nc n vb Cχ Cm B α e₀ Ecore Eouter : ℝ}
    (hχ : DifferentiableAt ℝ χ q) (hF : DifferentiableAt ℝ F q)
    (hr : DifferentiableAt ℝ r q) (hχlo : 0 ≤ χ q) (hχhi : χ q ≤ 1)
    (hvb : 1 / 2 ≤ vb) (hclose : |1 - vb| ≤ B * α) (hnc : |nc| ≤ 1)
    (hcore : |fderiv ℝ F q Z + v - nc / vb| ≤ Ecore)
    (houter : |fderiv ℝ r q Z + v - n| ≤ Eouter)
    (hcut : |fderiv ℝ χ q Z| ≤ Cχ / α) (hmatch : |F q - r q| ≤ Cm * (α ^ 2 + e₀)) :
    |fderiv ℝ (rayPrimitivePatch χ F r) q Z + v - (χ q * nc + (1 - χ q) * n)| ≤
      rayPrimitivePatchError Cχ Cm B α e₀ Ecore Eouter := by
  have hvb_pos : 0 < vb := lt_of_lt_of_le (by norm_num) hvb
  have hBα := (abs_nonneg _).trans hclose
  have hconversion : |nc / vb - nc| ≤ 2 * B * α := by
    have heq : nc / vb - nc = nc * (1 - vb) / vb := by
      field_simp [hvb_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos hvb_pos, div_le_iff₀ hvb_pos]
    calc
      |nc| * |1 - vb| ≤ 1 * (B * α) := mul_le_mul hnc hclose (abs_nonneg _) zero_le_one
      _ = (2 * B * α) * (1 / 2) := by ring
      _ ≤ (2 * B * α) * vb := mul_le_mul_of_nonneg_left hvb (by linarith only [hBα])
  have hcore' : |fderiv ℝ F q Z + v - nc| ≤ Ecore + 2 * B * α :=
    (abs_sub_le _ (nc / vb) _).trans (add_le_add hcore hconversion)
  have heq : fderiv ℝ (rayPrimitivePatch χ F r) q Z + v -
      (χ q * nc + (1 - χ q) * n) =
      χ q * (fderiv ℝ F q Z + v - nc) +
      (1 - χ q) * (fderiv ℝ r q Z + v - n) +
      fderiv ℝ χ q Z * (F q - r q) := by
    rw [fderiv_rayPrimitivePatch_apply hχ hF hr]
    ring
  rw [heq]
  have hcore_weight :
      |χ q * (fderiv ℝ F q Z + v - nc)| ≤ Ecore + 2 * B * α := by
    rw [abs_mul, abs_of_nonneg hχlo]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχhi).trans hcore'
  have houter_weight :
      |(1 - χ q) * (fderiv ℝ r q Z + v - n)| ≤ Eouter := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hχhi)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hχlo)).trans houter
  have hcut_weight :
      |fderiv ℝ χ q Z * (F q - r q)| ≤ (Cχ / α) * (Cm * (α ^ 2 + e₀)) := by
    rw [abs_mul]
    exact mul_le_mul hcut hmatch (abs_nonneg _) ((abs_nonneg _).trans hcut)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  unfold rayPrimitivePatchError
  linarith only [hcore_weight, houter_weight, hcut_weight]

/-- On a fixed overlap, the patched rate plus the control has magnitude at
least half the band threshold with the appropriate sign. The estimate is
uniform over all allowed controls outside the escape threshold. -/
theorem rayPrimitivePatch_oriented_slope
    {K : Set E} {Z : E → ℝ → E} {χ F r nc n vb escape : E → ℝ}
    {C₀ c₄ n₀ Cχ Cm B α e₀ Ecore Eouter : ℝ}
    (hn₀ : 0 < n₀)
    (hsmall : rayPrimitivePatchError Cχ Cm B α e₀ Ecore Eouter ≤ n₀ / 2)
    (hχ : ∀ q ∈ K, DifferentiableAt ℝ χ q)
    (hF : ∀ q ∈ K, DifferentiableAt ℝ F q)
    (hr : ∀ q ∈ K, DifferentiableAt ℝ r q)
    (hχrange : ∀ q ∈ K, χ q ∈ Icc (0 : ℝ) 1)
    (hvb : ∀ q ∈ K, c₄ < escape q → 1 / 2 ≤ vb q)
    (hclose : ∀ q ∈ K, |1 - vb q| ≤ B * α)
    (hnc : ∀ q ∈ K, |nc q| ≤ 1)
    (hcore : ∀ q ∈ K, ∀ v, |v| ≤ C₀ → c₄ < escape q →
      |fderiv ℝ F q (Z q v) + v - nc q / vb q| ≤ Ecore)
    (houter : ∀ q ∈ K, ∀ v, |v| ≤ C₀ →
      |fderiv ℝ r q (Z q v) + v - n q| ≤ Eouter)
    (hcut : ∀ q ∈ K, ∀ v, |v| ≤ C₀ → |fderiv ℝ χ q (Z q v)| ≤ Cχ / α)
    (hmatch : ∀ q ∈ K, |F q - r q| ≤ Cm * (α ^ 2 + e₀)) :
    ∀ q ∈ K, ∀ v, |v| ≤ C₀ → c₄ < escape q →
      0 < n₀ / 2 ∧
      (n₀ ≤ rayPrimitivePatch χ nc n q →
        n₀ / 2 ≤ fderiv ℝ (rayPrimitivePatch χ F r) q (Z q v) + v) ∧
      (rayPrimitivePatch χ nc n q ≤ -n₀ →
        fderiv ℝ (rayPrimitivePatch χ F r) q (Z q v) + v ≤ -(n₀ / 2)) := by
  intro q hq v hv hesc
  have hb := abs_fderiv_rayPrimitivePatch_add_control_sub_le
    (hχ q hq) (hF q hq) (hr q hq) (hχrange q hq).1 (hχrange q hq).2
    (hvb q hq hesc) (hclose q hq) (hnc q hq) (hcore q hq v hv hesc)
    (houter q hq v hv) (hcut q hq v hv) (hmatch q hq)
  change |fderiv ℝ (rayPrimitivePatch χ F r) q (Z q v) + v - rayPrimitivePatch χ nc n q| ≤ _ at hb
  obtain ⟨hlower, hupper⟩ := abs_le.mp (hb.trans hsmall)
  exact ⟨half_pos hn₀, fun hn ↦ by linarith only [hn, hlower],
    fun hn ↦ by linarith only [hn, hupper]⟩

/-- With fixed overlap constants the quantitative error tends to zero as
`α`, `e₀ / α`, and the two side errors tend to zero. -/
theorem tendsto_rayPrimitivePatchError {ι : Type*} {l : Filter ι}
    {α e₀ Ecore Eouter : ι → ℝ} (Cχ Cm B : ℝ)
    (hαpos : ∀ᶠ i in l, 0 < α i) (hα : Tendsto α l (𝓝 0))
    (he₀ : Tendsto (fun i ↦ e₀ i / α i) l (𝓝 0))
    (hcore : Tendsto Ecore l (𝓝 0)) (houter : Tendsto Eouter l (𝓝 0)) :
    Tendsto (fun i ↦ rayPrimitivePatchError Cχ Cm B (α i) (e₀ i) (Ecore i) (Eouter i))
      l (𝓝 0) := by
  have hbound : Tendsto (fun i ↦ Ecore i + Eouter i + (2 * B) * α i +
      (Cχ * Cm) * (α i + e₀ i / α i)) l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((hcore.add houter).add (hα.const_mul (2 * B))).add
        ((hα.add he₀).const_mul (Cχ * Cm))
  apply hbound.congr'
  filter_upwards [hαpos] with i hi
  unfold rayPrimitivePatchError
  field_simp [hi.ne']

/-- Any fixed positive cosine threshold eventually gives the smallness
condition for the uniform signed slope estimate. -/
theorem eventually_rayPrimitivePatchError_le_half {ι : Type*} {l : Filter ι}
    {α e₀ Ecore Eouter : ι → ℝ} {Cχ Cm B n₀ : ℝ} (hn₀ : 0 < n₀)
    (hαpos : ∀ᶠ i in l, 0 < α i) (hα : Tendsto α l (𝓝 0))
    (he₀ : Tendsto (fun i ↦ e₀ i / α i) l (𝓝 0))
    (hcore : Tendsto Ecore l (𝓝 0)) (houter : Tendsto Eouter l (𝓝 0)) :
    ∀ᶠ i in l, rayPrimitivePatchError Cχ Cm B (α i) (e₀ i) (Ecore i) (Eouter i) ≤ n₀ / 2 := by
  have ht := tendsto_rayPrimitivePatchError Cχ Cm B hαpos hα he₀ hcore houter
  exact ((tendsto_order.mp ht).2 _ (half_pos hn₀)).mono fun _ hi ↦ hi.le

end NLW
