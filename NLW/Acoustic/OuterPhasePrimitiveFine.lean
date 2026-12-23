module

public import NLW.Acoustic.OuterPhaseExpandTapered
import NLW.Acoustic.OuterPhaseExpandRemainder
import NLW.Acoustic.OuterPhaseExpandSlow
import NLW.Acoustic.OuterPhaseExpandFast
import NLW.Acoustic.OuterPhaseExpandPacketWave
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial derivative of the remainder of the inward expansion

Section 3.4, (3.30) and Theorem 2. For the bound `(κ - 1 / R)₊ ≤ C₁ ε` the first derivative in `κ`
of the slow and of the higher fast coefficients is needed with an error smaller than `ε`. It is at
most a constant of the history times `ε^(3/2)`.
-/

public section

noncomputable section

open Filter Function Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The slow coefficients with the radial taper: the first derivative in `κ` is at most `C ε^(3/2)`
for `κ > 1 - ε^(1/8)`. -/
theorem exists_outerPhaseSlowPart_radial_le : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (κ : ℝ),
    u.start < κ → ∀ n : UnitSphere,
      DifferentiableAt ℝ (H.outerPhaseExpandSlowPart u) (0, κ, (n : Space)) ∧
        |fderiv ℝ (H.outerPhaseExpandSlowPart u) (0, κ, (n : Space)) (0, 1, 0)| ≤
          C * u.eps ^ (3 / 2 : ℝ) := by
  obtain ⟨b, hb, hcut⟩ := exists_outerPhaseExpand_cutoff_scaled
  obtain ⟨C, hC, -, hslow⟩ := H.weighted 2 0 0 0
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  refine ⟨∑ _j ∈ Finset.range (r + 1), 36 * (b * C), Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun u κ hκ n ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  let w : ℕ → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  suffices h : OuterPhaseLeading u.radius 1 ((∑ _j ∈ Finset.range (r + 1), 36 * (b * C)) *
      u.eps ^ (3 / 2 : ℝ)) 0 0 ∅ w (H.outerPhaseExpandSlowPart u) κ n by
    refine ⟨h.regular.differentiableAt (by simp), ?_⟩
    have h₁ := h.radial_first
    rwa [sub_zero] at h₁
  rw [Finset.sum_mul]
  refine outerPhaseLeading_sum_empty _ fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let V : ℝ × Space → ℝ := sphereJointNormalExtension
    (fun t (y : UnitSphere) ↦ ((H.stage u r).slow () j).value (t, y))
  have hV : ContDiffOn ℝ ∞ V (Ici u.start ×ˢ univ) :=
    contDiffOn_sphereJointNormalExtension ((H.stage u r).slow () j).smooth (fun _ _ _ ↦ rfl)
  have hφ : ContDiff ℝ ∞ fun s ↦ u.eps ^ (j + 2) * inwardRadialCutoff (s / radialCut u.eps) :=
    contDiff_const.mul (contDiff_inwardRadialCutoff.comp (contDiff_id.div_const _))
  have h₁ := outerPhaseLeading_slow (J := u.radius) (ε := 1) (b := u.eps ^ (j + 2) * b)
    (X := C * u.lossScale ^ (8 * j + 2)) (η := 36 * (b * C) * u.eps ^ (3 / 2 : ℝ)) w hφ hV hκ
    (n := n) (fun i hi ↦ ?_) (fun l v hl ↦ ?_) one_pos le_rfl ?_
  · refine h₁.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    change _ * (_ * _) = _ * _ * _
    ring
  · rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hcut _ hK κ i hi) (by positivity)
  · have h₂ : (fun s ↦ scaledSphereWord u.radius v (fun x ↦ V (s, (x : Space))) n) =
        fun s ↦ scaledSphereWord u.radius v
          (fun x : UnitSphere ↦ ((H.stage u r).slow () j).value (s, (x : Space))) n := by
      funext s
      refine congrArg (fun f ↦ scaledSphereWord u.radius v f n) (funext fun x ↦ ?_)
      exact sphereJointNormalExtension_coe _ s x
    rw [h₂, ← scaledSphereWord_iteratedDerivWithin_comm (J := u.radius)
      ((H.stage u r).slow () j).smooth (fun _ _ _ ↦ rfl) l v hκ.le n]
    simpa only [pow_zero, div_one] using hslow r le_rfl u j hj' l v hl κ hκ.le n
  · have h₂ : u.eps ^ (j + 2) * u.lossScale ^ (8 * j + 2) ≤ u.eps ^ (3 / 2 : ℝ) := by
      refine H.outerPhaseExpand_pow_mul_loss u ?_
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      linarith only [this]
    calc _ = 36 * (b * C) * (u.eps ^ (j + 2) * u.lossScale ^ (8 * j + 2)) := by ring
      _ ≤ 36 * (b * C) * u.eps ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := (one_mul _).symm

/-- The higher fast coefficients with the cutoffs of a chart: the first derivative in `κ` is at most
`C ε^(3/2)` for `κ > 1 - ε^(1/8)`. -/
theorem exists_outerPhaseFastPart_radial_le : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (κ : ℝ),
    u.start < κ → ∀ (n : UnitSphere) (k : Fin (H.packet u).count) (θ : Angles),
      DifferentiableAt ℝ (H.outerPhaseExpandFastPart u k θ) (0, κ, (n : Space)) ∧
        |fderiv ℝ (H.outerPhaseExpandFastPart u k θ) (0, κ, (n : Space)) (0, 1, 0)| ≤
          C * u.eps ^ (3 / 2 : ℝ) := by
  obtain ⟨b, hb, hcut⟩ := exists_outerPhaseExpand_cutoff_two
  obtain ⟨b₁, hb₁, hspace⟩ := exists_outerPhaseExpandCut_two
  obtain ⟨C, hC, hfast⟩ := H.exists_outerPhaseExpand_fast_two
  obtain ⟨C', hC', hlead⟩ := H.exists_outerPhaseExpandFastPart_leading (ι := ℕ)
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  refine ⟨∑ _j ∈ Finset.range (r + 2), 2 * b * C, Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun u κ hκ n k θ ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hei : 1 ≤ u.eps⁻¹ := (one_le_inv₀ he).mpr he₁
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  have hKi : (radialCut u.eps)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hdiff : DifferentiableAt ℝ (H.outerPhaseExpandFastPart u k θ) (0, κ, (n : Space)) :=
    (hlead u κ hκ n k θ fun _ ↦ ⟨0, 0, 0, 0, 0⟩).regular.differentiableAt (by simp)
  refine ⟨hdiff, ?_⟩
  set χ := H.outerPhaseExpandCut u k (u.radius • (n : Space)) with hχ
  have hχ₁ : |χ| ≤ 1 := (hspace N Λ hN hΛ aStar d r H u k _).1
  -- The line in `κ` and the independent variables along it.
  have hline : HasDerivAt (fun s : ℝ ↦ ((0, s, (n : Space)) : Profile)) (0, 1, 0) κ :=
    (hasDerivAt_const κ (0 : ℝ)).prodMk ((hasDerivAt_id' κ).prodMk (hasDerivAt_const κ (n : Space)))
  let γ : ℝ → (ℝ × ℝ) × InwardTraceParameters := fun s ↦ H.outerPhaseExpandPoint u k θ (0, s, (n : Space))
  have hγ : HasDerivAt γ ((1, u.eps⁻¹), 0) κ := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ (s - 1) / u.eps) u.eps⁻¹ κ := by
      simpa only [one_div] using ((hasDerivAt_id' κ).sub_const 1).div_const u.eps
    have h₂ : HasDerivAt (fun s ↦ (γ s).2) 0 κ := hasDerivAt_const κ (γ κ).2
    exact ((hasDerivAt_id' κ).prodMk h₁).prodMk h₂
  have hγn : ‖(((1, u.eps⁻¹), 0) : (ℝ × ℝ) × InwardTraceParameters)‖ ≤ u.eps⁻¹ := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [norm_one]
      exact hei
    · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr he.le)]
    · rw [norm_zero]
      exact inv_nonneg.mpr he.le
  -- The derivative of the cutoff.
  have hc : HasDerivAt (fun s : ℝ ↦ inwardRadialCutoff (s / radialCut u.eps))
      (deriv inwardRadialCutoff (κ / radialCut u.eps) * (radialCut u.eps)⁻¹) κ := by
    have h₁ := (contDiff_inwardRadialCutoff.differentiable (by simp) (κ / radialCut u.eps)).hasDerivAt
    have h₂ : HasDerivAt (fun s : ℝ ↦ s / radialCut u.eps) (radialCut u.eps)⁻¹ κ := by
      simpa only [one_div] using (hasDerivAt_id' κ).div_const (radialCut u.eps)
    exact HasDerivAt.comp κ (h₂ := inwardRadialCutoff) (h := fun s : ℝ ↦ s / radialCut u.eps) h₁ h₂
  have hc₁ : |deriv inwardRadialCutoff (κ / radialCut u.eps) * (radialCut u.eps)⁻¹| ≤ b := by
    have h₁ : |deriv inwardRadialCutoff (κ / radialCut u.eps)| ≤ b := by
      have h₂ := (hcut (κ / radialCut u.eps)).2.first 1
      rw [norm_one, mul_one, fderiv_apply_one_eq_deriv] at h₂
      exact h₂
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hK))]
    exact (mul_le_mul h₁ hKi (inv_nonneg.mpr (zero_le_one.trans hK)) hb₀).trans_eq (mul_one b)
  -- One coefficient.
  let T (j : ℕ) : (ℝ × ℝ) × InwardTraceParameters → ℝ :=
    fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k (j + 1)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (r + 2)) : ∃ v : ℝ, |v| ≤ 2 * b * C * u.eps ^ (3 / 2 : ℝ) ∧
      HasDerivAt (fun s : ℝ ↦ u.eps ^ (j + 3) *
        (inwardRadialCutoff (s / radialCut u.eps) * χ * T j (γ s))) v κ := by
    have hj' : j + 1 ≤ r + 2 := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    set X := C * u.lossScale ^ (8 * (j + 1)) with hX
    have hloss : 0 ≤ u.lossScale := Real.rpow_nonneg he.le _
    have hX₀ : 0 ≤ X := by positivity
    obtain ⟨t₀, t₁⟩ := hfast u k (j + 1) hj' (γ κ) hκ
    have hT : HasDerivAt (fun s ↦ T j (γ s)) (fderiv ℝ (T j) (γ κ) ((1, u.eps⁻¹), 0)) κ :=
      ((t₁.regular.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt κ hγ
    have hT₁ : |fderiv ℝ (T j) (γ κ) ((1, u.eps⁻¹), 0)| ≤ X * u.eps⁻¹ :=
      (t₁.first _).trans (mul_le_mul_of_nonneg_left hγn hX₀)
    refine ⟨_, ?_, ((hc.mul_const χ).mul hT).const_mul (u.eps ^ (j + 3))⟩
    have e₁ : |deriv inwardRadialCutoff (κ / radialCut u.eps) * (radialCut u.eps)⁻¹ * χ * T j (γ κ)| ≤
        b * X * u.eps⁻¹ := by
      rw [abs_mul, abs_mul]
      calc _ ≤ b * 1 * X := mul_le_mul (mul_le_mul hc₁ hχ₁ (abs_nonneg _) hb₀) t₀ (abs_nonneg _)
            (by positivity)
        _ = b * X * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hei (by positivity)
    have e₂ : |inwardRadialCutoff (κ / radialCut u.eps) * χ * fderiv ℝ (T j) (γ κ) ((1, u.eps⁻¹), 0)| ≤
        b * X * u.eps⁻¹ := by
      rw [abs_mul, abs_mul]
      calc _ ≤ b * 1 * (X * u.eps⁻¹) := mul_le_mul (mul_le_mul ((hcut _).1.trans hb) hχ₁ (abs_nonneg _) hb₀)
            hT₁ (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have e₃ : u.eps ^ (j + 2) * u.lossScale ^ (8 * (j + 1)) ≤ u.eps ^ (3 / 2 : ℝ) := by
      refine H.outerPhaseExpand_pow_mul_loss u ?_
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      linarith only [this]
    rw [abs_mul, abs_of_pos (pow_pos he _)]
    calc _ ≤ u.eps ^ (j + 3) * (b * X * u.eps⁻¹ + b * X * u.eps⁻¹) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add e₁ e₂)) (by positivity)
      _ = 2 * b * C * (u.eps ^ (j + 2) * u.lossScale ^ (8 * (j + 1))) := by
          rw [hX, pow_succ u.eps (j + 2)]
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e₃ (by positivity)
  choose! v hv hvd using hterm
  have hsum : HasDerivAt (fun s : ℝ ↦ H.outerPhaseExpandFastPart u k θ (0, s, (n : Space)))
      (∑ j ∈ Finset.range (r + 2), v j) κ :=
    HasDerivAt.fun_sum fun j hj ↦ hvd j hj
  have hchain : HasDerivAt (fun s : ℝ ↦ H.outerPhaseExpandFastPart u k θ (0, s, (n : Space)))
      (fderiv ℝ (H.outerPhaseExpandFastPart u k θ) (0, κ, (n : Space)) (0, 1, 0)) κ :=
    HasFDerivAt.comp_hasDerivAt κ (l := H.outerPhaseExpandFastPart u k θ) hdiff.hasFDerivAt hline
  rw [hchain.unique hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hv)

end SeedTaperHistory

end NLW
