module

public import NLW.Acoustic.OuterExactModelWords
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of two approximate solutions on a short interval

Section 6.3, the comparison of the pieces of the reference near the first graph `s = ε² R₀`. The
estimate `exists_outerExactModel_difference` for two approximate solutions of the leading equation
is stated for intervals of length at least `2 ε`. The same statement holds on intervals of length at
least `ε²`: the parameters `ε`, `J` are replaced by `ε³`, `J / ε²`. This does not change the slow
radius `ε J`, and the letters of the rotations change by the factor `ε²`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The number of rotations in a word. -/
@[expose] def outerOverlapRotations : List MixedLetter → ℕ
  | [] => 0
  | some (.inr _) :: w => outerOverlapRotations w + 1
  | _ :: w => outerOverlapRotations w

theorem outerOverlapRotations_le (w : List MixedLetter) : outerOverlapRotations w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih =>
    rcases j with _ | j | i <;> simp only [outerOverlapRotations, List.length_cons] <;> omega

/-- The words with the radius multiplied by `c`. -/
theorem outerOverlap_word_radius (c J : ℝ) (F : Phys → ℝ) (w : List MixedLetter) (z : Phys) :
    dampingAmbientWord (c * J) F w z = c⁻¹ ^ outerOverlapRotations w * dampingAmbientWord J F w z := by
  have h : dampingAmbientWord (c * J) F w = c⁻¹ ^ outerOverlapRotations w • dampingAmbientWord J F w := by
    induction w with
    | nil =>
      funext z
      change F z = c⁻¹ ^ 0 * F z
      rw [pow_zero, one_mul]
    | cons j w ih =>
      funext z
      change fderiv ℝ (dampingAmbientWord (c * J) F w) z (dampingVelocity (c * J) j z) =
        c⁻¹ ^ outerOverlapRotations (j :: w) * fderiv ℝ (dampingAmbientWord J F w) z (dampingVelocity J j z)
      rw [ih, fderiv_const_smul_field]
      change c⁻¹ ^ outerOverlapRotations w * fderiv ℝ (dampingAmbientWord J F w) z
        (dampingVelocity (c * J) j z) = _
      rcases j with _ | j | i
      · rfl
      · rfl
      · have hv : dampingVelocity (c * J) (some (.inr i)) z = c⁻¹ • dampingVelocity J (some (.inr i)) z := by
          change ((0, (0, (c * J)⁻¹ • acousticOuterRotationVector z.2.2 i)) : Phys) =
            c⁻¹ • ((0, (0, J⁻¹ • acousticOuterRotationVector z.2.2 i)) : Phys)
          refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
          change (c * J)⁻¹ • acousticOuterRotationVector z.2.2 i =
            c⁻¹ • J⁻¹ • acousticOuterRotationVector z.2.2 i
          rw [smul_smul, mul_inv]
        rw [hv, map_smul, smul_eq_mul, outerOverlapRotations, pow_succ, mul_assoc]
  exact congrFun h z

/-- Section 6.3, the comparison of two approximate solutions on a short interval:
`exists_outerExactModel_difference` for `b - a ≥ ε²` instead of `b - a ≥ 2 ε`. The order `N`, the
exponent `q` of the polynomial bounds, the bound `Λ` of the height derivatives of the velocities and
the exponent `A` wanted are fixed. Then there are `A₀` and `ε₀` as follows. Let `0 < ε < ε₀`, `J >
0`, `ε J ≥ 9`, `ε² ≤ a`, `b ≤ 3 / 2` and `ε² ≤ b - a`. Let `G₁`, `G₂` satisfy the bounds of
`OuterExactModelTube` on the graphs over the disk of slow radius `17` about `p`, with residuals at
most `ε ^ A₀`. Suppose that on this disk the words of positive order of the height and all words of
`G₁`, `G₂` at the graphs, through order `N + 2`, are at most `ε ^ (-q)`, and that the words of order
at most one of `G₁ - G₂` on the initial graph are at most `ε ^ A₀`. Then the words through order `N`
of `G₁ - G₂`, at fixed height, are at most `ε ^ A` on all graphs `a ≤ t ≤ b` over `p`. The height is
smooth with nonzero speed, `G₁`, `G₂` are of class `C ^ (N + 2)`, and all three are periodic. -/
theorem exists_outerOverlap_difference (N q : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (A : ℕ) :
    ∃ (A₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ {L a b : ℝ} {ν : Angles} {p : UnitSphere} {h G₁ G₂ : Phys → ℝ} {ε J : ℝ}, 0 < ε → ε < ε₀ →
      9 ≤ ε * J → 0 < J → ε ^ 2 ≤ a → ε ^ 2 ≤ b - a → b ≤ 3 / 2 →
      OuterExactModelTube (ε * J) L ν a b 17 Λ (ε ^ A₀) p h G₁ G₂ →
      ContDiff ℝ ∞ h → (∀ z, dampingAmbientWord J h [none] z ≠ 0) →
      ContDiff ℝ (N + 2 : ℕ) G₁ → ContDiff ℝ (N + 2 : ℕ) G₂ →
      DampingPeriodic h → DampingPeriodic G₁ → DampingPeriodic G₂ →
      (∀ w : List MixedLetter, 0 < w.length → w.length ≤ N + 2 → ∀ t ∈ Icc a b,
        ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 17 →
          ‖dampingAmbientWord J h w (t, (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹) →
      (∀ w : List MixedLetter, w.length ≤ N + 2 → ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < 17 →
          ‖dampingAmbientWord J G₁ w (outerExactLift h (t, (θ, (y : Space))))‖ ≤ (ε ^ q)⁻¹ ∧
          ‖dampingAmbientWord J G₂ w (outerExactLift h (t, (θ, (y : Space))))‖ ≤ (ε ^ q)⁻¹) →
      (∀ w : List MixedLetter, w.length ≤ 1 → ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < 17 →
          ‖dampingAmbientWord J (fun q ↦ G₁ q - G₂ q) w (outerExactLift h (a, (θ, (y : Space))))‖ ≤ ε ^ A₀) →
      ∀ w : List MixedLetter, w.length ≤ N → ∀ t ∈ Icc a b, ∀ θ : Angles,
        ‖dampingAmbientWord J (fun q ↦ G₁ q - G₂ q) w (outerExactLift h (t, (θ, (p : Space))))‖ ≤ ε ^ A := by
  obtain ⟨A₁, ε₁, hε₁, hmain⟩ := exists_outerExactModel_difference N q Λ hΛ (A + 2 * N)
  refine ⟨3 * A₁, min ε₁ (1 / 2), lt_min hε₁ (by norm_num), ?_⟩
  intro L a b ν p h G₁ G₂ ε J hε hε₀ hQ hJ ha hab hb H hh hne h₁ h₂ hhp hp₁ hp₂ hheight hbound hinit w hw t ht θ
  have hεh : ε < 1 / 2 := hε₀.trans_le (min_le_right _ _)
  have hε' : ε ≤ 1 := hεh.le.trans (by norm_num)
  have h2 : 0 < ε ^ 2 := pow_pos hε 2
  have h3 : 0 < ε ^ 3 := pow_pos hε 3
  have h3ε : ε ^ 3 ≤ ε := pow_le_of_le_one hε.le hε' (by norm_num)
  let c := (ε ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr h2
  have hci : c⁻¹ = ε ^ 2 := inv_inv _
  have hQ' : ε ^ 3 * (c * J) = ε * J := by
    simp only [c]
    field_simp
  -- The words with the new radius are not larger.
  have hword (F : Phys → ℝ) (v : List MixedLetter) (z : Phys) :
      ‖dampingAmbientWord (c * J) F v z‖ ≤ ‖dampingAmbientWord J F v z‖ := by
    rw [outerOverlap_word_radius, hci, norm_mul, norm_pow, Real.norm_of_nonneg h2.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h2.le (pow_le_one₀ hε.le hε'))
  have hq : (ε ^ q)⁻¹ ≤ ((ε ^ 3) ^ q)⁻¹ :=
    inv_anti₀ (pow_pos h3 q) (pow_le_pow_left₀ h3.le h3ε q)
  have hA : ε ^ (3 * A₁) = (ε ^ 3) ^ A₁ := pow_mul _ _ _
  have hres := hmain (L := L) (a := a) (b := b) (ν := ν) (p := p) (h := h) (G₁ := G₁) (G₂ := G₂) (ε := ε ^ 3)
    (J := c * J) h3 (h3ε.trans_lt (hε₀.trans_le (min_le_left _ _))) (by rw [hQ']; exact hQ) (mul_pos hc hJ)
    ((pow_le_pow_left₀ h3.le h3ε 2).trans ha)
    (by
      have h : 2 * ε ^ 3 = ε ^ 2 * (2 * ε) := by ring
      rw [h]
      exact (mul_le_of_le_one_right h2.le (by linarith only [hεh])).trans hab) hb
    (by rw [hQ', ← hA]; exact H) hh hne h₁ h₂ hhp hp₁ hp₂
    (fun v h₀ h₁ t ht θ y hy ↦ (hword h v _).trans
      ((hheight v h₀ h₁ t ht θ y (by rwa [hQ'] at hy)).trans hq))
    (fun v hv t ht θ y hy ↦ by
      have hb := hbound v hv t ht θ y (by rwa [hQ'] at hy)
      exact ⟨(hword G₁ v _).trans (hb.1.trans hq), (hword G₂ v _).trans (hb.2.trans hq)⟩)
    (fun v hv θ y hy ↦ (hword _ v _).trans ((hinit v hv θ y (by rwa [hQ'] at hy)).trans_eq hA)) w hw t ht θ
  rw [outerOverlap_word_radius, hci, norm_mul, norm_pow, Real.norm_of_nonneg h2.le] at hres
  set k := outerOverlapRotations w
  have hk : k ≤ N := (outerOverlapRotations_le w).trans hw
  have hkp : 0 < (ε ^ 2) ^ k := pow_pos h2 k
  refine le_of_mul_le_mul_left (hres.trans ?_) hkp
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one hε.le hε' (by omega)

end NLW
