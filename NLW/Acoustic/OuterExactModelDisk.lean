module

public import NLW.Acoustic.OuterExactModelCurrent
public import NLW.Acoustic.OuterExactDiskEnergy
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactDiskEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy of the difference of two approximate solutions of the leading equation

Section 4.4, (4.19) and (4.22), and Section 6.3, the comparison on the overlaps of the charts and
the slow region. For two functions which satisfy the bounds of `OuterExactModelTube` over a slow
disk, among them bounded height derivatives of the velocities and the bound `δ` of the residuals of
the leading equation, the sum of the order-zero energy of the difference and of `δ²` times the
measure of the disk grows at most by a power of `s / s₀`. The residual of a chart solution is not
zero, since it solves the flat equation.

The results summarized here hold under the hypotheses of `OuterExactModelTube.energy_le`.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The pointwise bounds of two approximate solutions of the leading equation on the graphs `κ = h (t, θ, y)`
over the disk of radius `ρ` about `p` on the sphere of radius `Q`, for `a ≤ t ≤ b`: the velocities
are between `1 / 2` and `2`, their height derivatives at most `Λ`, the derivative of the height in `t` is between `-2` and
`-1 / 2`, the time coefficient is between `t / 4` and `4`, and the square of the slope of the
graphs at most `t / 4`. The residuals of the leading equation for both functions are at most `δ` there. -/
structure OuterExactModelTube (Q L : ℝ) (ν : Angles) (a b ρ Λ δ : ℝ) (p : UnitSphere)
    (h G₁ G₂ : Phys → ℝ) : Prop where
  rate₁ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    outerExactModelRate Q h G₁ (t, (θ, (y : Space))) ∈ Icc (1 / 2) 2
  rate₂ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    outerExactModelRate Q h G₂ (t, (θ, (y : Space))) ∈ Icc (1 / 2) 2
  second₁ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    |2 * dampingAmbientWord Q G₁ [none, none] (outerExactLift h (t, (θ, (y : Space))))| ≤ Λ
  second₂ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    |2 * dampingAmbientWord Q G₂ [none, none] (outerExactLift h (t, (θ, (y : Space))))| ≤ Λ
  speed : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    dampingAmbientWord Q h [none] (t, (θ, (y : Space))) ∈ Icc (-2) (-(1 / 2 : ℝ))
  mass : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    outerExactModelMass Q ν h G₁ (t, (θ, (y : Space))) ∈ Icc (t / 4) 4
  slope : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    ∑ i : Fin 3, dampingAmbientWord Q h [some (.inr i)] (t, (θ, (y : Space))) ^ 2 ≤ t / 4
  equation₁ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    |outerExactModel Q L ν G₁ (outerExactLift h (t, (θ, (y : Space))))| ≤ δ
  equation₂ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
    |outerExactModel Q L ν G₂ (outerExactLift h (t, (θ, (y : Space))))| ≤ δ

theorem OuterExactModelTube.mono {Q L : ℝ} {ν : Angles} {a b ρ Λ δ δ' : ℝ} {p : UnitSphere}
    {h G₁ G₂ : Phys → ℝ} (H : OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂) (hδ : δ ≤ δ') :
    OuterExactModelTube Q L ν a b ρ Λ δ' p h G₁ G₂ :=
  { H with
    equation₁ := fun t ht θ y hy ↦ (H.equation₁ t ht θ y hy).trans hδ
    equation₂ := fun t ht θ y hy ↦ (H.equation₂ t ht θ y hy).trans hδ }

private theorem sum_three (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- The density is comparable to the sum of the squares. -/
private theorem density_bounds {A D : ℝ} {N T : Fin 3 → ℝ} (hN : ∑ i, N i ^ 2 ≤ A) :
    (A * D ^ 2 + ∑ i, T i ^ 2) / 4 ≤ A * D ^ 2 / 2 + (∑ i, T i ^ 2) / 2 + D * (∑ i, N i * T i) / 2 ∧
      A * D ^ 2 / 2 + (∑ i, T i ^ 2) / 2 + D * (∑ i, N i * T i) / 2 ≤ A * D ^ 2 + ∑ i, T i ^ 2 := by
  have h₁ : 0 ≤ ∑ i, (D * N i + T i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∑ i, (D * N i - T i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h₃ : D ^ 2 * ∑ i, N i ^ 2 ≤ D ^ 2 * A := mul_le_mul_of_nonneg_left hN (sq_nonneg D)
  have h₄ : 0 ≤ ∑ i, T i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h₅ : 0 ≤ ∑ i, N i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h₆ : 0 ≤ A * D ^ 2 := mul_nonneg (h₅.trans hN) (sq_nonneg D)
  simp only [sum_three] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> nlinarith only [h₁, h₂, h₃, h₄, h₆]

/-- The lateral flux is at most `6 r t ^ (-1/2)` times the density. -/
private theorem flux_bound {t A D c r : ℝ} {n T : Fin 3 → ℝ} {e : ℝ} (ht : 0 < t) (hA : t / 4 ≤ A)
    (hr : 0 ≤ r) (hn : ∑ i, n i ^ 2 ≤ r ^ 2) (hc : |c| ≤ 2) (he : (A * D ^ 2 + ∑ i, T i ^ 2) / 4 ≤ e) :
    ∑ i, n i * (-(c * D * T i / 2)) ≤ r * (6 * (1 / √t)) * e := by
  have h₁ := outerSlow_flux_le (s := t / 2) (A := A) (w := D) (r := r) (h := n) (P := T)
    (by positivity) (by linarith only [hA]) hr hn
  have h₂ := outerSlow_flux_le (s := t / 2) (A := A) (w := -D) (r := r) (h := n) (P := T)
    (by positivity) (by linarith only [hA]) hr hn
  have hsqrt : 1 / √(t / 2) ≤ 3 / 2 * (1 / √t) := by
    have hs := Real.sqrt_pos.mpr ht
    have hs₂ := Real.sqrt_pos.mpr (half_pos ht)
    rw [div_le_iff₀ hs₂, mul_assoc, one_div, ← div_eq_inv_mul, ← Real.sqrt_div' _ ht.le]
    have h : 2 / 3 ≤ √(t / 2 / t) := by
      refine Real.le_sqrt_of_sq_le ?_
      field_simp
      norm_num
    linarith only [h]
  set M := A * D ^ 2 + ∑ i, T i ^ 2
  have hA₀ : 0 ≤ A := (by positivity : (0 : ℝ) ≤ t / 4).trans hA
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hA₀ (sq_nonneg D)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hS : |∑ i, n i * (D * T i)| ≤ r * (3 / 2 * (1 / √t)) * M := by
    have hle : r * (1 / √(t / 2)) * M ≤ r * (3 / 2 * (1 / √t)) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hr) hM
    refine abs_le.mpr ⟨?_, h₁.trans hle⟩
    have h₂' : -(∑ i, n i * (D * T i)) ≤ r * (1 / √(t / 2)) * M := by
      have e₁ : ∑ i, n i * (-D * T i) = -(∑ i, n i * (D * T i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← e₁]
      simpa only [neg_sq] using h₂
    linarith only [h₂', hle]
  have hE : ∑ i, n i * (-(c * D * T i / 2)) = -(c / 2) * ∑ i, n i * (D * T i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hc' : |-(c / 2)| ≤ 1 := by
    rw [abs_neg, abs_div, abs_two]
    linarith only [hc]
  have hst : 0 ≤ r * (3 / 2 * (1 / √t)) := by positivity
  rw [hE]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  calc _ ≤ 1 * (r * (3 / 2 * (1 / √t)) * M) := mul_le_mul hc' hS (abs_nonneg _) zero_le_one
    _ ≤ r * (3 / 2 * (1 / √t)) * (4 * e) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith only [he]) hst
    _ = _ := by ring

variable {Q L : ℝ} {ν : Angles} {a b ρ Λ δ : ℝ} {p : UnitSphere} {h G₁ G₂ : Phys → ℝ}

private theorem periodic_lift {f : Phys → ℝ} (hh : DampingPeriodic h) (hf : DampingPeriodic f) :
    DampingPeriodic fun z ↦ f (outerExactLift h z) := by
  intro t θ y
  have h₁ := hh t θ y
  constructor
  · change f (h _, ((θ.1 + 1, θ.2), y)) = f (h _, (θ, y))
    rw [h₁.1]
    exact (hf _ θ y).1
  · change f (h _, ((θ.1, θ.2 + 1), y)) = f (h _, (θ, y))
    rw [h₁.2]
    exact (hf _ θ y).2

theorem periodic_outerExactModelRate {d : Phys → ℝ} (hh : DampingPeriodic h) (hd : DampingPeriodic d) :
    DampingPeriodic (outerExactModelRate Q h d) := fun t θ y ↦
  ⟨congrArg (2 * ·) (periodic_lift (f := dampingAmbientWord Q d [none]) hh (hd.word _) t θ y).1,
    congrArg (2 * ·) (periodic_lift (f := dampingAmbientWord Q d [none]) hh (hd.word _) t θ y).2⟩

theorem periodic_outerExactModelSlope {d : Phys → ℝ} (hh : DampingPeriodic h) (hd : DampingPeriodic d)
    (i : Fin 3) : DampingPeriodic (outerExactModelSlope Q h d i) :=
  periodic_lift (f := dampingAmbientWord Q d [some (.inr i)]) hh (hd.word _)

/-- At a point of the tube the density is at least a quarter and at most the whole sum of the
squares, with the coefficient `A` on the square of the rate. -/
theorem OuterExactModelTube.density (H : OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂) {t : ℝ}
    (ht : t ∈ Icc a b) (θ : Angles) {y : UnitSphere} (hy : Q * ‖(y : Space) - p‖ < ρ) (d : Phys → ℝ) :
    let z : Phys := (t, (θ, (y : Space)))
    let M := outerExactModelMass Q ν h G₁ z * outerExactModelRate Q h d z ^ 2 +
      ∑ i, outerExactModelSlope Q h d i z ^ 2
    M / 4 ≤ outerExactModelDensity Q ν h G₁ d z ∧ outerExactModelDensity Q ν h G₁ d z ≤ M :=
  density_bounds ((H.slope t ht θ y hy).trans (H.mass t ht θ y hy).1)

/-- The product of the rate with the difference of the residuals. -/
private theorem forcing_le {c D E₁ E₂ δ : ℝ} (hc : |c| ≤ 2) (h₁ : |E₁| ≤ δ) (h₂ : |E₂| ≤ δ) :
    -(c * D * (E₁ - E₂)) ≤ D ^ 2 + 4 * δ ^ 2 := by
  have hE : |E₁ - E₂| ≤ 2 * δ := (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have h : |c * D * (E₁ - E₂)| ≤ 2 * |D| * (2 * δ) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hE (abs_nonneg _) (by positivity)
  have hs := sq_nonneg (|D| - 2 * δ)
  have hD := sq_abs D
  nlinarith only [neg_abs_le (c * D * (E₁ - E₂)), h, hs, hD]

/-- The energy estimate for a density of class `C¹` which equals the sum of the actual one and of `δ²` near the
tube. -/
private theorem energy_le_aux (H : OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂)
    (hQ : 0 < Q) (ha : 0 < a) (hab : a < b) (hb : b ≤ 8) (hΛ : 0 ≤ Λ) (hρ : 6 * outerSlowReach a b < ρ)
    (hh : ContDiff ℝ 2 h) (h₁ : ContDiff ℝ 2 G₁) (h₂ : ContDiff ℝ 2 G₂) (hhp : DampingPeriodic h)
    (hp₁ : DampingPeriodic G₁) (hp₂ : DampingPeriodic G₂)
    {e : Phys → ℝ} (he : ContDiff ℝ 1 e) (hep : DampingPeriodic e)
    (hde : ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      e =ᶠ[nhds (t, (θ, (y : Space)))]
        fun z ↦ outerExactModelDensity Q ν h G₁ (fun q ↦ G₁ q - G₂ q) z + δ ^ 2) :
    ∀ t ∈ Icc a b, ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p t}, dampingDescend e t x ∂μ ≤
      (t / a) ^ (16 * (2 + 12 * Λ)) *
        ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p a}, dampingDescend e a x ∂μ := by
  let d : Phys → ℝ := fun q ↦ G₁ q - G₂ q
  have hd : ContDiff ℝ 2 d := h₁.sub h₂
  have hdp : DampingPeriodic d := fun t θ y ↦
    ⟨congrArg₂ (· - ·) (hp₁ t θ y).1 (hp₂ t θ y).1, congrArg₂ (· - ·) (hp₁ t θ y).2 (hp₂ t θ y).2⟩
  have hh₁ : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hDs : ContDiff ℝ 1 (outerExactModelRate Q h d) := contDiff_outerExactModelRate (k := 1) hh₁ hd
  have hTs (i : Fin 3) : ContDiff ℝ 1 (outerExactModelSlope Q h d i) :=
    contDiff_outerExactModelSlope (k := 1) hh₁ hd i
  have hhn : ContDiff ℝ 1 (dampingAmbientWord Q h [none]) := contDiff_word_one (k := 1) hh none
  have hPs (j : Letter) : ContDiff ℝ 1 (outerExactModelFlux Q ν h d j) := by
    rcases j with k | i
    · exact (((hhn.mul contDiff_const).mul (hDs.pow 2)).div_const 2).neg
    · exact (((hhn.mul hDs).mul (hTs i)).div_const 2).neg
  have hDp := periodic_outerExactModelRate (Q := Q) hhp hdp
  have hTp := periodic_outerExactModelSlope (Q := Q) hhp hdp
  have hnp := hhp.word (J := Q) [none]
  have hPp (j : Letter) : DampingPeriodic (outerExactModelFlux Q ν h d j) := by
    intro t θ y
    rcases j with k | i
    · constructor
      · simp only [outerExactModelFlux, (hnp t θ y).1, (hDp t θ y).1]
      · simp only [outerExactModelFlux, (hnp t θ y).2, (hDp t θ y).2]
    · constructor
      · simp only [outerExactModelFlux, (hnp t θ y).1, (hDp t θ y).1, (hTp i t θ y).1]
      · simp only [outerExactModelFlux, (hnp t θ y).2, (hDp t θ y).2, (hTp i t θ y).2]
  have hin {t : ℝ} (ht : t ∈ Ioo a b) {y : UnitSphere} (hy : y ∈ outerExactShrunk Q a ρ 6 p t) :
      Q * ‖(y : Space) - p‖ < ρ := by
    have h₀ := outerSlowReach_mono a ht.1.le
    rw [outerSlowReach_self] at h₀
    have h : Q * ‖(y : Space) - p‖ < ρ - 6 * outerSlowReach a t := hy
    linarith only [h, h₀]
  refine outerExact_disk_energy hQ ha hab (by norm_num) hρ p he hPs hep hPp (fun t ht θ y hy ↦ ?_)
    (fun t ht θ y hy ↦ ?_)
  · have hy' := hin ht hy
    have ht' := Ioo_subset_Icc_self ht
    have ht₀ : 0 < t := ha.trans ht.1
    have r₁ := H.rate₁ t ht' θ y hy'
    have r₂ := H.rate₂ t ht' θ y hy'
    have k₁ := H.second₁ t ht' θ y hy'
    have k₂ := H.second₂ t ht' θ y hy'
    have hs := H.speed t ht' θ y hy'
    have hm := (H.mass t ht' θ y hy').1
    have hdd := (H.density ht' θ hy' d).1
    have hbal := outerExactModel_balance (ν := ν) (d := d) hh h₁ h₂ rfl (by linarith only [r₁.1] :
      outerExactModelRate Q h G₁ (t, (θ, (y : Space))) > 0).ne' (by linarith only [r₂.1] :
        outerExactModelRate Q h G₂ (t, (θ, (y : Space))) > 0).ne' L
    have hforce := forcing_le (D := outerExactModelRate Q h d (t, (θ, (y : Space))))
      (abs_le.mpr ⟨hs.1, by linarith only [hs.2]⟩) (H.equation₁ t ht' θ y hy') (H.equation₂ t ht' θ y hy')
    have hev := hde t ht θ y hy'
    have hword : dampingAmbientWord Q e [none] (t, (θ, (y : Space))) =
        dampingAmbientWord Q (outerExactModelDensity Q ν h G₁ d) [none] (t, (θ, (y : Space))) :=
      congrArg (fun T : Phys →L[ℝ] ℝ ↦ T (dampingVelocity Q none (t, (θ, (y : Space)))))
        ((hev.fderiv_eq (𝕜 := ℝ)).trans (fderiv_add_const _))
    rw [hword, hev.self_of_nhds]
    refine hbal.trans_le ?_
    set z : Phys := (t, (θ, (y : Space)))
    set R₁ := outerExactModelRate Q h G₁ z
    set R₂ := outerExactModelRate Q h G₂ z
    set K₁ := 2 * dampingAmbientWord Q G₁ [none, none] (outerExactLift h z)
    set K₂ := 2 * dampingAmbientWord Q G₂ [none, none] (outerExactLift h z)
    set D := outerExactModelRate Q h d z
    set c := dampingAmbientWord Q h [none] z
    have hR₁ : 0 < R₁ := by linarith only [r₁.1]
    have hR₂ : 0 < R₂ := by linarith only [r₂.1]
    have b₁ : |K₁ / R₁ ^ 2| ≤ 4 * Λ := by
      rw [abs_div, abs_of_pos (pow_pos hR₁ 2), div_le_iff₀ (pow_pos hR₁ 2)]
      nlinarith only [k₁, r₁.1, hΛ, mul_nonneg hΛ (sub_nonneg.mpr r₁.1)]
    have b₂ : |K₂ / (R₁ * R₂)| ≤ 4 * Λ := by
      have hp : 1 / 4 ≤ R₁ * R₂ := by nlinarith only [r₁.1, r₂.1]
      rw [abs_div, abs_of_pos (mul_pos hR₁ hR₂), div_le_iff₀ (mul_pos hR₁ hR₂)]
      nlinarith only [k₂, hΛ, mul_nonneg hΛ (sub_nonneg.mpr hp)]
    have hcoef : -c * ((1 + K₁ / R₁ ^ 2) / 2 - K₂ / (R₁ * R₂)) ≤ 1 + 12 * Λ := by
      have h₃ : (1 + K₁ / R₁ ^ 2) / 2 - K₂ / (R₁ * R₂) ≤ (1 + 12 * Λ) / 2 := by
        linarith only [(abs_le.mp b₁).2, (abs_le.mp b₂).1]
      have hc₀ : 0 ≤ -c := by linarith only [hs.2]
      refine (mul_le_mul_of_nonneg_left h₃ hc₀).trans ?_
      nlinarith only [hs.1, hΛ]
    have hD : t * D ^ 2 ≤ 16 * outerExactModelDensity Q ν h G₁ d z := by
      have hT : 0 ≤ ∑ i, outerExactModelSlope Q h d i z ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have := mul_le_mul_of_nonneg_right hm (sq_nonneg D)
      have hdd' : (outerExactModelMass Q ν h G₁ z * D ^ 2 +
        ∑ i, outerExactModelSlope Q h d i z ^ 2) / 4 ≤ outerExactModelDensity Q ν h G₁ d z := hdd
      linarith only [this, hdd', hT]
    have hmain := mul_le_mul_of_nonneg_right hcoef (sq_nonneg D)
    have hone : 0 ≤ 2 + 12 * Λ := by positivity
    have htb : t * δ ^ 2 ≤ 8 * δ ^ 2 := mul_le_mul_of_nonneg_right (ht.2.le.trans hb) (sq_nonneg δ)
    have hΛδ : 0 ≤ Λ * δ ^ 2 := mul_nonneg hΛ (sq_nonneg δ)
    rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]
    calc _ ≤ ((1 + 12 * Λ) * D ^ 2 + (D ^ 2 + 4 * δ ^ 2)) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hmain, hforce]) ht₀.le
      _ = (2 + 12 * Λ) * (t * D ^ 2) + 4 * (t * δ ^ 2) := by ring
      _ ≤ (2 + 12 * Λ) * (16 * outerExactModelDensity Q ν h G₁ d z) + 4 * (8 * δ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hD hone) (mul_le_mul_of_nonneg_left htb (by norm_num))
      _ ≤ _ := by linarith only [hΛδ]
  · have hy' := hin ht hy
    have ht' := Ioo_subset_Icc_self ht
    have ht₀ : 0 < t := ha.trans ht.1
    have hr₀ : 0 ≤ Q * ‖(y : Space) - p‖ := mul_nonneg hQ.le (norm_nonneg _)
    have hy₁ : Q * ‖(y : Space) - p‖ ≤ ρ - 6 * outerSlowReach a t := le_of_lt hy
    have hs := H.speed t ht' θ y hy'
    rw [Fintype.sum_sum_type, (hde t ht θ y hy').self_of_nhds]
    have hzero (k : Fin 2) : Q ^ 2 * ⟪(y : Space), outerExactStep Q (.inl k) (p : Space)⟫_ℝ *
        outerExactModelFlux Q ν h d (.inl k) (t, (θ, (y : Space))) = 0 := by
      simp only [outerExactStep, inner_zero_right, mul_zero, zero_mul]
    simp only [hzero, Finset.sum_const_zero, zero_add]
    exact flux_bound ht₀ (H.mass t ht' θ y hy').1 (hr₀.trans hy₁)
      ((sum_sq_outerSlow_height_le hQ p y).trans (pow_le_pow_left₀ hr₀ hy₁ 2))
      (abs_le.mpr ⟨hs.1, by linarith only [hs.2]⟩)
        ((H.density ht' θ hy' d).1.trans (le_add_of_nonneg_right (sq_nonneg δ)))

/-- A smooth function equal to the inverse near the values between `1 / 2` and `2`. -/
private theorem exists_smooth_inverse : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ r > 2 / 5, f r = 1 / r := by
  refine ⟨fun r ↦ Real.smoothTransition (10 * r - 3) * r⁻¹, contDiff_iff_contDiffAt.mpr fun r ↦ ?_,
    fun r hr ↦ ?_⟩
  · by_cases hr : r = 0
    · have h : (fun r : ℝ ↦ Real.smoothTransition (10 * r - 3) * r⁻¹) =ᶠ[nhds r] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds (show r < 1 / 10 by rw [hr]; norm_num)] with s hs
        rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hs]), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.mul (contDiffAt_inv ℝ hr)
  · change Real.smoothTransition (10 * r - 3) * r⁻¹ = 1 / r
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hr]), one_mul, one_div]

/-- Section 6.3, the comparison on overlaps, at order zero. In the tube let `e` be the density of
the energy of the difference of the two functions plus `δ²`, where `δ` bounds the residuals of the
leading equation. The integral of `e` over the shrinking disks of initial radius `ρ` and speed `6 t
^ (-1/2)` grows at most by the factor `(t / a) ^ (16 (2 + 12 Λ))`. The functions `G₁`, `G₂` and the
height are of class `C²` and periodic, `0 < a < b ≤ 8`, `Q > 0`, `Λ ≥ 0` and `ρ > 6 * outerSlowReach
a b`; the residuals are bounded on the graphs over the disk only. -/
theorem OuterExactModelTube.energy_le (H : OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂)
    (hQ : 0 < Q) (ha : 0 < a) (hab : a < b) (hb : b ≤ 8) (hΛ : 0 ≤ Λ) (hρ : 6 * outerSlowReach a b < ρ)
    (hh : ContDiff ℝ 2 h) (h₁ : ContDiff ℝ 2 G₁) (h₂ : ContDiff ℝ 2 G₂) (hhp : DampingPeriodic h)
    (hp₁ : DampingPeriodic G₁) (hp₂ : DampingPeriodic G₂) :
    ∃ e : Phys → ℝ, ContDiff ℝ 1 e ∧ DampingPeriodic e ∧
      (∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
        e (t, (θ, (y : Space))) =
          outerExactModelDensity Q ν h G₁ (fun q ↦ G₁ q - G₂ q) (t, (θ, (y : Space))) + δ ^ 2) ∧
      ∀ t ∈ Icc a b, ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p t}, dampingDescend e t x ∂μ ≤
        (t / a) ^ (16 * (2 + 12 * Λ)) *
          ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ 6 p a}, dampingDescend e a x ∂μ := by
  obtain ⟨f, hf, hinv⟩ := exists_smooth_inverse
  let d : Phys → ℝ := fun q ↦ G₁ q - G₂ q
  have hd : ContDiff ℝ 2 d := h₁.sub h₂
  have hdp : DampingPeriodic d := fun t θ y ↦
    ⟨congrArg₂ (· - ·) (hp₁ t θ y).1 (hp₂ t θ y).1, congrArg₂ (· - ·) (hp₁ t θ y).2 (hp₂ t θ y).2⟩
  have hh₁ : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hDs : ContDiff ℝ 1 (outerExactModelRate Q h d) := contDiff_outerExactModelRate (k := 1) hh₁ hd
  have hRs : ContDiff ℝ 1 (outerExactModelRate Q h G₁) := contDiff_outerExactModelRate (k := 1) hh₁ h₁
  have hTs (i : Fin 3) : ContDiff ℝ 1 (outerExactModelSlope Q h d i) :=
    contDiff_outerExactModelSlope (k := 1) hh₁ hd i
  have hws (j : AcousticMixedLetter) : ContDiff ℝ 1 (dampingAmbientWord Q h [j]) :=
    contDiff_word_one (k := 1) hh j
  have hDp := periodic_outerExactModelRate (Q := Q) hhp hdp
  have hRp := periodic_outerExactModelRate (Q := Q) hhp hp₁
  have hTp := periodic_outerExactModelSlope (Q := Q) hhp hdp
  have hwp (j : AcousticMixedLetter) := hhp.word (J := Q) [j]
  let A : Phys → ℝ := fun z ↦ f (outerExactModelRate Q h G₁ z) - h z +
    (ν.1 * dampingAmbientWord Q h [some (.inl 0)] z + ν.2 * dampingAmbientWord Q h [some (.inl 1)] z)
  let e : Phys → ℝ := fun z ↦ A z * outerExactModelRate Q h d z ^ 2 / 2 +
    (∑ i, outerExactModelSlope Q h d i z ^ 2) / 2 + outerExactModelRate Q h d z *
      (∑ i, dampingAmbientWord Q h [some (.inr i)] z * outerExactModelSlope Q h d i z) / 2 + δ ^ 2
  have hA : ContDiff ℝ 1 A := (((hf.of_le (by simp)).comp hRs).sub hh₁).add
    ((contDiff_const.mul (hws _)).add (contDiff_const.mul (hws _)))
  have he : ContDiff ℝ 1 e := ((((hA.mul (hDs.pow 2)).div_const 2).add
    ((ContDiff.sum fun i _ ↦ (hTs i).pow 2).div_const 2)).add
      ((hDs.mul (ContDiff.sum fun i _ ↦ (hws _).mul (hTs i))).div_const 2)).add contDiff_const
  have hep : DampingPeriodic e := by
    intro t θ y
    constructor
    · simp only [e, A, (hRp t θ y).1, (hhp t θ y).1, (hDp t θ y).1, (fun j ↦ (hwp j t θ y).1),
        (fun i ↦ (hTp i t θ y).1)]
    · simp only [e, A, (hRp t θ y).2, (hhp t θ y).2, (hDp t θ y).2, (fun j ↦ (hwp j t θ y).2),
        (fun i ↦ (hTp i t θ y).2)]
  have hde (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (y : UnitSphere) (hy : Q * ‖(y : Space) - p‖ < ρ) :
      e =ᶠ[nhds (t, (θ, (y : Space)))] fun z ↦ outerExactModelDensity Q ν h G₁ d z + δ ^ 2 := by
    have h₀ := (H.rate₁ t ht θ y hy).1
    have h₀' : 2 / 5 < outerExactModelRate Q h G₁ (t, (θ, (y : Space))) :=
      lt_of_lt_of_le (by norm_num) h₀
    filter_upwards [hRs.continuous.continuousAt.eventually (lt_mem_nhds h₀')] with z hz
    simp only [e, A, outerExactModelDensity, outerExactModelMass, hinv _ hz]
  exact ⟨e, he, hep, fun t ht θ y hy ↦ (hde t ht θ y hy).self_of_nhds,
    energy_le_aux H hQ ha hab hb hΛ hρ hh h₁ h₂ hhp hp₁ hp₂ he hep
      fun t ht θ y hy ↦ hde t (Ioo_subset_Icc_self ht) θ y hy⟩

end NLW
