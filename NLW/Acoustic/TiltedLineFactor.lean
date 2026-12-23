module

public import NLW.Acoustic.TiltedLineScale
public import NLW.Acoustic.TiltedShiftedRays
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial factor of a tilted time function

The continuation in the proof of Theorem 3(ii), and Section 4.1, (4.8). For a time function `τ` with
the geometry `TiltedRadii`, the factor `√τ / ‖y‖` carries the levels of `τ` to spheres. It is used
only near the region `τ ≥ a`; below a slightly smaller level it is replaced by a constant through a
cutoff in `τ`. The resulting factor is smooth and positive on all slow variables, and the radius
still increases along the rays.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The cutoff in the time function: zero up to `b`, one from `b₁`. -/
private def tiltedLineStep (b b₁ t : ℝ) : ℝ := Real.smoothTransition ((t - b) / (b₁ - b))

/-- The square of the radial factor. -/
private def tiltedLineSquare (τ : Slow → ℝ) (b b₁ κ : ℝ) (z : Slow) : ℝ :=
  κ + tiltedLineStep b b₁ (τ z) * (τ z * (‖z.2‖ ^ 2)⁻¹ - κ)

section Step

variable {b b₁ : ℝ}

private theorem contDiff_tiltedLineStep : ContDiff ℝ ∞ (tiltedLineStep b b₁) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem tiltedLineStep_zero (hb : b < b₁) {t : ℝ} (ht : t ≤ b) :
    tiltedLineStep b b₁ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hb).le)

private theorem tiltedLineStep_one (hb : b < b₁) {t : ℝ} (ht : b₁ ≤ t) :
    tiltedLineStep b b₁ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hb)).mpr (by linarith))

private theorem tiltedLineStep_mem (t : ℝ) :
    0 ≤ tiltedLineStep b b₁ t ∧ tiltedLineStep b b₁ t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem exists_deriv_tiltedLineStep (hb : b < b₁) (t : ℝ) :
    ∃ d, HasDerivAt (tiltedLineStep b b₁) d t ∧ 0 ≤ d ∧ (t < b → d = 0) := by
  have hd := ((contDiff_tiltedLineStep (b := b) (b₁ := b₁)).differentiable (by simp) t).hasDerivAt
  have hm : Monotone (tiltedLineStep b b₁) := fun x y hxy ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hb).le)
  refine ⟨_, hd, hm.deriv_nonneg, fun ht ↦ ?_⟩
  have h : tiltedLineStep b b₁ =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds ht] with x hx using tiltedLineStep_zero hb (le_of_lt hx)
  rw [h.deriv_eq, deriv_const]

end Step

/-- The numbers used in the cutoff: `b < b₁ < a`, the ball of radius `ρ₀` lies
below the level `b`, and `κ` is at most `b` and one. -/
private structure TiltedLineCut (τ : Slow → ℝ) (ρ₀ a b b₁ κ : ℝ) : Prop where
  hb : 0 < b
  hbb : b < b₁
  hba : b₁ < a
  ha1 : a < 1
  hκ : 0 < κ
  hκb : κ ≤ b
  below : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b

variable {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' : ℝ}

private theorem exists_tiltedLineCut (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') :
    ∃ b b₁ κ, TiltedLineCut τ ρ₀ a b b₁ κ := by
  obtain ⟨b, hb, hba, hin⟩ := H.exists_level
  obtain ⟨b₁, h₁, h₂⟩ := exists_between hba
  obtain ⟨-, -, -, hS', hS, -, hσ⟩ := H.radii
  have hu : ‖(((0, 0), EuclideanSpace.single 0 1) : Slow).2‖ = 1 := by simp
  have h₃ := H.outside ((0, 0), EuclideanSpace.single 0 1) (by rw [hu]; linarith)
  rw [H.sphere _ (by rw [hu]; exact hσ.le), hu, one_pow] at h₃
  exact ⟨b, b₁, b, hb, h₁, h₂, H.levels.2.trans h₃, hb, le_rfl, hin⟩

variable {b b₁ κ : ℝ}

/-- Where the cutoff does not vanish, `τ / ‖y‖²` is at least `κ`. -/
private theorem TiltedLineCut.quotient (C : TiltedLineCut τ ρ₀ a b b₁ κ)
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {z : Slow} (hz : b ≤ τ z) :
    0 < ‖z.2‖ ∧ κ ≤ τ z * (‖z.2‖ ^ 2)⁻¹ := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hz0 : 0 < ‖z.2‖ := by
    refine hρ₀.trans (not_le.mp fun h ↦ ?_)
    linarith [C.below z h]
  refine ⟨hz0, ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hκ1 : κ ≤ 1 := C.hκb.trans (C.hbb.trans (C.hba.trans C.ha1)).le
  rcases le_total 1 ‖z.2‖ with h1 | h1
  · rw [H.sphere z (H.radii.2.2.2.2.2.2.le.trans h1)]
    exact mul_le_of_le_one_left (sq_nonneg _) hκ1
  · refine le_trans ?_ (C.hκb.trans hz)
    exact mul_le_of_le_one_right C.hκ.le (pow_le_one₀ (norm_nonneg _) h1)

private theorem TiltedLineCut.square_pos (C : TiltedLineCut τ ρ₀ a b b₁ κ)
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (z : Slow) : κ ≤ tiltedLineSquare τ b b₁ κ z := by
  refine le_add_of_nonneg_right ?_
  rcases lt_or_ge (τ z) b with hz | hz
  · rw [tiltedLineStep_zero C.hbb hz.le, zero_mul]
  · exact mul_nonneg (tiltedLineStep_mem _).1 (sub_nonneg.mpr (C.quotient H hz).2)

private theorem TiltedLineCut.contDiff_square (C : TiltedLineCut τ ρ₀ a b b₁ κ)
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') : ContDiff ℝ ∞ (tiltedLineSquare τ b b₁ κ) := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  rcases eq_or_ne z.2 0 with hz | hz
  · have he : tiltedLineSquare τ b b₁ κ =ᶠ[𝓝 z] fun _ ↦ κ := by
      have hO : IsOpen {x : Slow | ‖x.2‖ < ρ₀} := isOpen_lt continuous_snd.norm continuous_const
      filter_upwards [hO.mem_nhds (show ‖z.2‖ < ρ₀ by rwa [hz, norm_zero])] with x hx
      rw [tiltedLineSquare, tiltedLineStep_zero C.hbb (C.below x (le_of_lt hx)).le, zero_mul,
        add_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have h₁ : ContDiffAt ℝ ∞ (fun z : Slow ↦ (‖z.2‖ ^ 2)⁻¹) z :=
      ((contDiff_snd.norm_sq ℝ).contDiffAt).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    exact contDiffAt_const.add ((contDiff_tiltedLineStep.comp H.smooth).contDiffAt.mul
      ((H.smooth.contDiffAt.mul h₁).sub contDiffAt_const))

/-- The radial derivative of the square of the factor. -/
private theorem TiltedLineCut.radial_square (C : TiltedLineCut τ ρ₀ a b b₁ κ)
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (z : Slow) :
    0 < 2 * tiltedLineSquare τ b b₁ κ z +
      fderiv ℝ (tiltedLineSquare τ b b₁ κ) z (0, z.2) := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hq := ((C.contDiff_square H).differentiable (by simp) z).hasFDerivAt
  rcases lt_or_ge ‖z.2‖ ρ₀ with hz | hz
  · have he : tiltedLineSquare τ b b₁ κ =ᶠ[𝓝 z] fun _ ↦ κ := by
      have hO : IsOpen {x : Slow | ‖x.2‖ < ρ₀} := isOpen_lt continuous_snd.norm continuous_const
      filter_upwards [hO.mem_nhds hz] with x hx
      rw [tiltedLineSquare, tiltedLineStep_zero C.hbb (C.below x (le_of_lt hx)).le, zero_mul,
        add_zero]
    rw [he.fderiv_eq, fderiv_fun_const, he.eq_of_nhds]
    simpa using C.hκ
  have hz0 : 0 < ‖z.2‖ := hρ₀.trans_le hz
  have hT := H.radial z hz
  set T' := fderiv ℝ τ z (0, z.2)
  obtain ⟨d, hd, hd0, hdb⟩ := exists_deriv_tiltedLineStep C.hbb (τ z)
  have hray : HasDerivAt (fun s : ℝ ↦ ((z.1, s • z.2) : Slow)) (0, z.2) 1 := by
    simpa only [one_smul] using (hasDerivAt_const (1 : ℝ) z.1).prodMk
      ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
  have he : ((z.1, (1 : ℝ) • z.2) : Slow) = z := by rw [one_smul]
  have h₁ : HasDerivAt (fun s : ℝ ↦ τ (z.1, s • z.2)) T' 1 := by
    have h := ((H.smooth.differentiable (by simp)) z).hasFDerivAt
    rw [← he] at h
    have h' := h.comp_hasDerivAt (1 : ℝ) hray
    rwa [he] at h'
  have h₂ : HasDerivAt (fun s : ℝ ↦ (‖s • z.2‖ ^ 2)⁻¹) (-2 * (‖z.2‖ ^ 2)⁻¹) 1 := by
    have h := (((hasDerivAt_id' (1 : ℝ)).pow 2).inv (by norm_num)).mul_const (‖z.2‖ ^ 2)⁻¹
    have hf : (fun s : ℝ ↦ (‖s • z.2‖ ^ 2)⁻¹) = fun s : ℝ ↦ (s ^ 2)⁻¹ * (‖z.2‖ ^ 2)⁻¹ := by
      funext s
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_inv]
    rw [hf]
    refine h.congr_deriv ?_
    norm_num
  have h₃ : HasDerivAt (fun s : ℝ ↦ tiltedLineSquare τ b b₁ κ (z.1, s • z.2))
      (d * T' * (τ z * (‖z.2‖ ^ 2)⁻¹ - κ) + tiltedLineStep b b₁ (τ z) *
        (T' * (‖z.2‖ ^ 2)⁻¹ + τ z * (-2 * (‖z.2‖ ^ 2)⁻¹))) 1 := by
    have hd' : HasDerivAt (tiltedLineStep b b₁) d (τ (z.1, (1 : ℝ) • z.2)) := by rwa [he]
    have h := ((hd'.comp (1 : ℝ) h₁).mul ((h₁.mul h₂).sub_const κ)).const_add κ
    refine h.congr_deriv ?_
    simp only [comp_apply, one_smul, Pi.mul_apply]
  have h₄ : HasDerivAt (fun s : ℝ ↦ tiltedLineSquare τ b b₁ κ (z.1, s • z.2))
      (fderiv ℝ (tiltedLineSquare τ b b₁ κ) z (0, z.2)) 1 := by
    rw [← he] at hq
    have h' := hq.comp_hasDerivAt (1 : ℝ) hray
    rwa [he] at h'
  rw [h₄.unique h₃, tiltedLineSquare]
  obtain ⟨hχ0, hχ1⟩ := tiltedLineStep_mem (b := b) (b₁ := b₁) (τ z)
  set χ := tiltedLineStep b b₁ (τ z)
  have hn : 0 < (‖z.2‖ ^ 2)⁻¹ := by positivity
  have h₅ : 0 ≤ d * T' * (τ z * (‖z.2‖ ^ 2)⁻¹ - κ) := by
    rcases lt_or_ge (τ z) b with hzb | hzb
    · rw [hdb hzb, zero_mul, zero_mul]
    · exact mul_nonneg (mul_nonneg hd0 hT.le) (sub_nonneg.mpr (C.quotient H hzb).2)
  have h₆ : 0 < 2 * κ * (1 - χ) + χ * (T' * (‖z.2‖ ^ 2)⁻¹) := by
    rcases hχ1.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero, zero_add, one_mul]
      exact mul_pos hT hn
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos two_pos C.hκ) (sub_pos.mpr h))
        (mul_nonneg hχ0 (mul_pos hT hn).le)
  linarith

/-- Theorem 3(ii), and Section 4.1, (4.8): for a time function with the geometry `TiltedRadii` there
is a radial factor, periodic in the angles, whose map carries the region `τ < a` to the region `‖y‖²
< a`, and for which the square norm of the image point is `τ` near every point with `a ≤ τ`. -/
theorem TiltedRadii.exists_tiltedLineFactor (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') :
    ∃ l : Slow → ℝ, TiltedLineFactor l ∧ Periodic l ((1, 0), 0) ∧ Periodic l ((0, 1), 0) ∧
      (∀ z, τ z < a ↔ ‖(tiltedLineRadialMap l z).2‖ ^ 2 < a) ∧
      ∀ z, a ≤ τ z → ∀ᶠ x in 𝓝 z, ‖(tiltedLineRadialMap l x).2‖ ^ 2 = τ x := by
  obtain ⟨b, b₁, κ, C⟩ := exists_tiltedLineCut H
  let q := tiltedLineSquare τ b b₁ κ
  have hq0 (z : Slow) : 0 < q z := C.hκ.trans_le (C.square_pos H z)
  have hqs : ContDiff ℝ ∞ q := C.contDiff_square H
  have hper {d : Angles} (hd : Periodic τ (d, 0)) : Periodic (fun z ↦ √(q z)) (d, 0) := fun z ↦ by
    simp only [q, tiltedLineSquare, hd z, Prod.snd_add, add_zero]
  have hnorm (z : Slow) : ‖(tiltedLineRadialMap (fun z ↦ √(q z)) z).2‖ ^ 2 = q z * ‖z.2‖ ^ 2 := by
    change ‖√(q z) • z.2‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hq0 z).le]
  have hone {z : Slow} (hz : b₁ ≤ τ z) : q z * ‖z.2‖ ^ 2 = τ z := by
    have h := (C.quotient H (C.hbb.le.trans hz)).1
    simp only [q, tiltedLineSquare, tiltedLineStep_one C.hbb hz]
    field_simp
    ring
  refine ⟨fun z ↦ √(q z), ⟨hqs.sqrt fun z ↦ (hq0 z).ne', fun z ↦ Real.sqrt_pos.mpr (hq0 z),
    fun z ↦ ?_, fun z hz ↦ ?_⟩, hper H.periodic₁, hper H.periodic₂, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have h := ((hqs.differentiable (by simp) z).hasFDerivAt.sqrt (hq0 z).ne').fderiv
    have h' : fderiv ℝ (fun z ↦ √(q z)) z (0, z.2) =
        1 / (2 * √(q z)) * fderiv ℝ q z (0, z.2) := by
      rw [h]
      rfl
    have hs : 0 < √(q z) := Real.sqrt_pos.mpr (hq0 z)
    have hsq : √(q z) * √(q z) = q z := Real.mul_self_sqrt (hq0 z).le
    have h₂ : √(q z) + 1 / (2 * √(q z)) * fderiv ℝ q z (0, z.2) =
        (2 * q z + fderiv ℝ q z (0, z.2)) / (2 * √(q z)) := by
      have h₃ : 1 / (2 * √(q z)) * fderiv ℝ q z (0, z.2) * (2 * √(q z)) =
          fderiv ℝ q z (0, z.2) := by
        rw [one_div, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
      rw [eq_div_iff (by positivity)]
      linear_combination 2 * hsq + h₃
    rw [h', h₂]
    exact div_pos (C.radial_square H z) (by positivity)
  · have hτ : τ z = ‖z.2‖ ^ 2 := H.sphere z (H.radii.2.2.2.2.2.2.le.trans hz)
    have h1 : 1 ≤ ‖z.2‖ ^ 2 := one_le_pow₀ hz
    have h := hone (z := z) (by rw [hτ]; linarith [C.hba, C.ha1])
    rw [hτ] at h
    have : q z = 1 := by
      have hne : ‖z.2‖ ^ 2 ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)
    simp only [this, Real.sqrt_one]
  · rw [hnorm]
    rcases le_or_gt b₁ (τ z) with hz | hz
    · rw [hone hz]
    · refine iff_of_true (hz.trans C.hba) (lt_of_le_of_lt ?_ C.hba)
      rcases (norm_nonneg z.2).eq_or_lt with h0 | h0
      · rw [← h0, zero_pow two_ne_zero, mul_zero]
        exact (C.hb.trans C.hbb).le
      have h1 : ‖z.2‖ < 1 := by
        refine not_le.mp fun h ↦ ?_
        have hτ : τ z = ‖z.2‖ ^ 2 := H.sphere z (H.radii.2.2.2.2.2.2.le.trans h)
        linarith [one_le_pow₀ (n := 2) h, C.hba, C.ha1]
      obtain ⟨hχ0, hχ1⟩ := tiltedLineStep_mem (b := b) (b₁ := b₁) (τ z)
      have he : q z * ‖z.2‖ ^ 2 = (1 - tiltedLineStep b b₁ (τ z)) * (κ * ‖z.2‖ ^ 2) +
          tiltedLineStep b b₁ (τ z) * τ z := by
        simp only [q, tiltedLineSquare]
        field_simp
        ring
      have hκ : κ * ‖z.2‖ ^ 2 ≤ b₁ := (mul_le_of_le_one_right C.hκ.le
        (pow_le_one₀ h0.le h1.le)).trans (C.hκb.trans C.hbb.le)
      rw [he]
      have h₂ := mul_le_mul_of_nonneg_left hκ (sub_nonneg.mpr hχ1)
      have h₃ := mul_le_mul_of_nonneg_left hz.le hχ0
      linarith
  · have hO : IsOpen {x : Slow | b₁ < τ x} := isOpen_lt continuous_const H.smooth.continuous
    filter_upwards [hO.mem_nhds (C.hba.trans_le hz)] with x hx
    rw [hnorm, hone (le_of_lt hx)]

end NLW
