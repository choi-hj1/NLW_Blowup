module

public import NLW.Acoustic.OuterExactModelPoint
public import NLW.Acoustic.OuterExactInterpolate
public import NLW.Acoustic.OuterExactUnlift
import all NLW.Acoustic.OuterExactModelPoint
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactFootWords
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of two approximate solutions of the leading equation on an overlap

Section 6.3, the comparison on the overlaps of the charts and the slow region. Two functions near
the graphs over a slow disk, with derivatives of polynomial size in `ε⁻¹`, whose residuals of the
leading equation are at most a high power of `ε` and whose data are equal up to this power on the
initial graph, are equal up to a prescribed power of `ε` with their derivatives, on all later graphs
over the center of the disk. The exponent wanted for the data and the residuals depends on the
exponent wanted for the difference, on the order, on the polynomial bounds and on the bound of the
second height derivatives, but not on `J`.

The results summarized here hold under the hypotheses of `exists_outerExactModel_difference`.
-/

public section

open Function Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

variable {ε J : ℝ}

/-- One letter with the slow radius `ε J`. -/
private theorem slow_letter_eq (F : Phys → ℝ) (i : Fin 3) (z : Phys) :
    dampingAmbientWord (ε * J) F [some (.inr i)] z = ε⁻¹ * dampingAmbientWord J F [some (.inr i)] z := by
  have hv : dampingVelocity (ε * J) (some (.inr i)) z = ε⁻¹ • dampingVelocity J (some (.inr i)) z := by
    change ((0, (0, (ε * J)⁻¹ • acousticOuterRotationVector z.2.2 i)) : Phys) =
      ε⁻¹ • ((0, (0, J⁻¹ • acousticOuterRotationVector z.2.2 i)) : Phys)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    change _ = ε⁻¹ • J⁻¹ • acousticOuterRotationVector z.2.2 i
    rw [smul_smul, mul_inv]
  exact (congrArg (fderiv ℝ F z) hv).trans (map_smul _ _ _)

private theorem abs_slow_word_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (F : Phys → ℝ) {w : List MixedLetter}
    (hw : w.length ≤ 1) (z : Phys) :
    |dampingAmbientWord (ε * J) F w z| ≤ ε⁻¹ * |dampingAmbientWord J F w z| := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hself : |dampingAmbientWord J F w z| ≤ ε⁻¹ * |dampingAmbientWord J F w z| :=
    le_mul_of_one_le_left (abs_nonneg _) h1
  match w with
  | [] => exact hself
  | [none] => exact hself
  | [some (.inl _)] => exact hself
  | [some (.inr i)] =>
    rw [slow_letter_eq F i z, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  | _ :: _ :: _ => simp at hw

private theorem word_const_mul {c : ℝ} {F : Phys → ℝ} (hF : ContDiff ℝ 1 F) {w : List MixedLetter}
    (hw : w.length ≤ 1) (z : Phys) :
    dampingAmbientWord J (fun z ↦ c * F z) w z = c * dampingAmbientWord J F w z := by
  match w with
  | [] => rfl
  | [j] =>
    change fderiv ℝ (fun z ↦ c * F z) z _ = c * fderiv ℝ F z _
    rw [fderiv_const_mul (hF.differentiable (by simp) z)]
    rfl
  | _ :: _ :: _ => simp at hw

/-- The initial and pointwise bounds of the first derivatives, in powers of `ε`. -/
private theorem exists_first_power (q : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (A₁ : ℕ) :
    ∃ (A₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ A₁ ≤ A₀ ∧
      ∀ {L a b : ℝ} {ν : Angles} {p : UnitSphere} {h G₁ G₂ : Phys → ℝ} {ε J : ℝ}, 0 < ε → ε < ε₀ →
      9 ≤ ε * J → 0 < J → ε ^ 2 ≤ a → a < b → b ≤ 3 / 2 →
      OuterExactModelTube (ε * J) L ν a b 17 Λ (ε ^ A₀) p h G₁ G₂ →
      ContDiff ℝ ∞ h → ContDiff ℝ 2 G₁ → ContDiff ℝ 2 G₂ →
      DampingPeriodic h → DampingPeriodic G₁ → DampingPeriodic G₂ →
      (∀ w : List MixedLetter, 0 < w.length → w.length ≤ 1 → ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < 17 → ‖dampingAmbientWord J h w (t, (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹) →
      (∀ w : List MixedLetter, w.length ≤ 2 → ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < 17 →
          ‖dampingAmbientWord J (fun q ↦ G₁ q - G₂ q) w (outerExactLift h (t, (θ, (y : Space))))‖ ≤
            2 * (ε ^ q)⁻¹) →
      (∀ w : List MixedLetter, w.length ≤ 1 → ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < 17 →
          ‖dampingAmbientWord J (fun q ↦ G₁ q - G₂ q) w (outerExactLift h (a, (θ, (y : Space))))‖ ≤ ε ^ A₀) →
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 1 →
        |outerExactModelRate (ε * J) h (fun q ↦ G₁ q - G₂ q) (t, (θ, (y : Space)))| ≤ ε ^ A₁ := by
  obtain ⟨K, hK, hrestrict⟩ := exists_outerExactRestrict_allWord_le (W := ℝ) 1
  let C := 16 * (2 + 12 * Λ)
  let nC := ⌈C⌉₊
  let m := 23 + 8 * q + 3 * nC
  let A' := 3 * A₁ + m
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨A' + 2, min (1 / 1363673088) K⁻¹, lt_min (by norm_num) (inv_pos.mpr hK₀),
    (min_le_left _ _).trans (by norm_num), by omega, ?_⟩
  intro L a b ν p h G₁ G₂ ε J hε hε₀ hQ hJ ha hab hb H hh h₁ h₂ hhp hp₁ hp₂ hheight hbound hinit t ht θ y hy
  have hεs : ε < 1 / 1363673088 := hε₀.trans_le (min_le_left _ _)
  have hKε : K ≤ ε⁻¹ := by
    have h := (hε₀.trans_le (min_le_right _ _)).le
    exact (le_inv_comm₀ hK₀ hε).mpr h
  have hε₁ : ε ≤ 1 := hεs.le.trans (by norm_num)
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have h2ε : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos hε]
    exact hεs.le.trans (by norm_num)
  have ha₀ : 0 < a := (pow_pos hε 2).trans_le ha
  let d : Phys → ℝ := fun q ↦ G₁ q - G₂ q
  have hd : ContDiff ℝ 2 d := h₁.sub h₂
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by simp)
  let B := (ε ^ (2 * q + 5))⁻¹
  have hB : 0 < B := inv_pos.mpr (pow_pos hε _)
  have hqi : 1 ≤ (ε ^ q)⁻¹ := (one_le_inv₀ (pow_pos hε q)).mpr (pow_le_one₀ hε.le hε₁)
  let R (j : MixedLetter) : Phys → ℝ := outerExactRestrict h (dampingAmbientWord J d [j])
  have hdj (j : MixedLetter) : ContDiff ℝ 1 (dampingAmbientWord J d [j]) :=
    contDiff_word_one (k := 1) hd j
  have hRs (j : MixedLetter) : ContDiff ℝ 1 (R j) := (hdj j).comp (contDiff_outerExactLift (k := 1) hh₁)
  -- The words of the first derivatives along the graphs.
  have hRB (j : MixedLetter) (w : List MixedLetter) (hw : w.length ≤ 1) (t : ℝ) (ht : t ∈ Icc a b)
      (θ : Angles) (y : UnitSphere) (hy : ε * J * ‖(y : Space) - p‖ < 17) :
      ‖dampingAmbientWord J (R j) w (t, (θ, (y : Space)))‖ ≤ K * (ε ^ q)⁻¹ ^ 1 * (2 * (ε ^ q)⁻¹) :=
    hrestrict hqi hh (fun p h₀ h₁ ↦ hheight p h₀ h₁ t ht θ y hy) (hdj j).contDiffAt (fun p hp ↦ by
      rw [← outerExactWord_append]
      exact hbound _ (by simp; omega) t ht θ y hy) w hw
  have hFB {c : ℝ} (hc : |c| ≤ 2 * ε⁻¹) (j : MixedLetter) (w : List MixedLetter) (hw : w.length ≤ 1)
      (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (y : UnitSphere) (hy : ε * J * ‖(y : Space) - p‖ < 17) :
      |dampingAmbientWord (ε * J) (fun z ↦ c * R j z) w (t, (θ, (y : Space)))| ≤ B := by
    refine (abs_slow_word_le hε hε₁ _ hw _).trans ?_
    rw [word_const_mul (hRs j) hw, abs_mul]
    have h := hRB j w hw t ht θ y hy
    rw [Real.norm_eq_abs] at h
    calc _ ≤ ε⁻¹ * ((2 * ε⁻¹) * (K * (ε ^ q)⁻¹ ^ 1 * (2 * (ε ^ q)⁻¹))) := by gcongr
      _ ≤ ε⁻¹ * ((ε⁻¹ * ε⁻¹) * (ε⁻¹ * (ε ^ q)⁻¹ ^ 1 * (ε⁻¹ * (ε ^ q)⁻¹))) := by gcongr
      _ = B := by
        simp only [B]
        simp only [pow_one, ← mul_inv]
        congr 1
        ring
  have hrate : outerExactModelRate (ε * J) h d = fun z ↦ 2 * R none z := rfl
  have hslope (i : Fin 3) : outerExactModelSlope (ε * J) h d i = fun z ↦ ε⁻¹ * R (some (.inr i)) z :=
    funext fun z ↦ slow_letter_eq d i (outerExactLift h z)
  have h2c : |(2 : ℝ)| ≤ 2 * ε⁻¹ := by
    rw [abs_two]
    linarith only [hεi]
  have hσ : 2 * ε ^ (A' + 2) ≤ ε ^ A' ∧ ε⁻¹ * ε ^ (A' + 2) ≤ ε ^ A' := by
    have hp : 0 < ε ^ A' := pow_pos hε _
    have e₁ : ε ^ (A' + 2) = ε ^ A' * ε ^ 2 := pow_add _ _ _
    have h2 : 2 * ε ^ 2 ≤ 1 := by nlinarith only [hε, hεs]
    refine ⟨by rw [e₁]; nlinarith only [h2, hp], ?_⟩
    rw [e₁, show ε⁻¹ * (ε ^ A' * ε ^ 2) = ε ^ A' * ε by field_simp]
    exact mul_le_of_le_one_right hp.le hε₁
  have hsix := H.first_le (σ := ε ^ A') (B := B) (F := outerExactModelRate (ε * J) h d)
    (by linarith only [hQ]) ha₀ hab hb hΛ le_rfl (by linarith only [hQ]) hB
    (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right A' 2)) (hh.of_le (by simp)) h₁ h₂ hhp hp₁ hp₂
    (Or.inl rfl) (fun θ y hy ↦ by
      change |2 * dampingAmbientWord J d [none] (outerExactLift h (a, (θ, (y : Space))))| ≤ _
      rw [abs_mul, abs_two]
      exact (mul_le_mul_of_nonneg_left (hinit [none] le_rfl θ y hy) zero_le_two).trans hσ.1)
    (fun i θ y hy ↦ by
      rw [congrFun (hslope i), abs_mul, abs_of_pos (inv_pos.mpr hε)]
      exact (mul_le_mul_of_nonneg_left (hinit [some (.inr i)] le_rfl θ y hy) (by positivity)).trans hσ.2)
    (fun w hw t ht θ y hy ↦ by rw [hrate]; exact hFB h2c none w hw t ht θ y hy) ht θ hy
  -- The powers of `ε`.
  have hta : t / a ≤ (ε ^ 3)⁻¹ := by
    have ht₂ : t ≤ 3 / 2 := ht.2.trans hb
    calc t / a ≤ (3 / 2) / ε ^ 2 := div_le_div₀ (by norm_num) ht₂ (pow_pos hε 2) ha
      _ = 3 / 2 * (ε ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ε⁻¹ * (ε ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [h2ε]) (by positivity)
      _ = (ε ^ 3)⁻¹ := by rw [← mul_inv]; congr 1; ring
  have hta₁ : 1 ≤ t / a := (one_le_div ha₀).mpr ht.1
  have hpow : (t / a) ^ C ≤ (ε ^ (3 * nC))⁻¹ := by
    calc (t / a) ^ C ≤ (t / a) ^ (nC : ℝ) := Real.rpow_le_rpow_of_exponent_le hta₁ (Nat.le_ceil C)
      _ = (t / a) ^ nC := Real.rpow_natCast _ _
      _ ≤ (ε ^ 3)⁻¹ ^ nC := pow_le_pow_left₀ (by positivity) hta nC
      _ = _ := by rw [inv_pow, ← pow_mul]
  have hai : a⁻¹ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (pow_pos hε 2) ha
  have hnum : (4718592 : ℝ) * 17 ^ 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    exact hεs.le.trans (by norm_num)
  have hF6 : outerExactModelRate (ε * J) h d (t, (θ, (y : Space))) ^ 6 ≤ (ε ^ A₁) ^ 6 := by
    refine hsix.trans ?_
    calc 4718592 * a⁻¹ * B ^ 4 * 17 ^ 2 * (t / a) ^ C * (ε ^ A') ^ 2 =
          (4718592 * 17 ^ 2) * a⁻¹ * B ^ 4 * (t / a) ^ C * (ε ^ A') ^ 2 := by ring
      _ ≤ ε⁻¹ * (ε ^ 2)⁻¹ * B ^ 4 * (ε ^ (3 * nC))⁻¹ * (ε ^ A') ^ 2 := by gcongr
      _ = (ε ^ m)⁻¹ * (ε ^ A') ^ 2 := by
        simp only [B, m]
        rw [inv_pow, ← mul_inv, ← mul_inv, ← mul_inv]
        congr 2
        ring
      _ = ε ^ (6 * A₁) * ε ^ m := by
        simp only [A']
        field_simp
        ring
      _ ≤ ε ^ (6 * A₁) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε₁) (by positivity)
      _ = _ := by rw [mul_one, mul_comm 6, pow_mul]
  rw [← (by decide : Even 6).pow_abs] at hF6
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).mp hF6

/-- Section 6.3, the comparison on overlaps. The order `N`, the exponent `q` of the polynomial
bounds, the bound `Λ` of the height derivatives of the velocities and the exponent `A` wanted are
fixed. Then there are an exponent `A₀` and `ε₀` as follows. Let `ε < ε₀`, `ε J ≥ 9` and `ε² ≤ a`, `b
≤ 3 / 2`, `2 ε ≤ b - a`. Let `G₁`, `G₂` satisfy the bounds of `OuterExactModelTube` on the graphs
over the disk of slow radius `17` about `p`, with residuals of the leading equation at most `ε ^
A₀`. Suppose that on this disk the words of the height and of `G₁`, `G₂` at the graphs through order
`N + 2` are at most `ε ^ (-q)`, and that the words of order at most one of `G₁ - G₂` on the initial
graph are at most `ε ^ A₀`. Then the words through order `N` of `G₁ - G₂`, at fixed height, are at
most `ε ^ A` on all graphs `a ≤ t ≤ b` over `p`. Here the height is smooth with nonzero speed, `G₁`,
`G₂` are of class `C ^ (N + 2)`, and all three are periodic. -/
theorem exists_outerExactModel_difference (N q : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (A : ℕ) :
    ∃ (A₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ {L a b : ℝ} {ν : Angles} {p : UnitSphere} {h G₁ G₂ : Phys → ℝ} {ε J : ℝ}, 0 < ε → ε < ε₀ →
      9 ≤ ε * J → 0 < J → ε ^ 2 ≤ a → 2 * ε ≤ b - a → b ≤ 3 / 2 →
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
  obtain ⟨K₃, P, hK₃, hunlift⟩ := exists_outerExact_unlift N
  obtain ⟨K₂, hK₂, hrestrict⟩ := exists_outerExactRestrict_allWord_le (W := ℝ) (N + 1)
  let q'' := q * (N + 1) + q + 2
  obtain ⟨A₂, -, hinter⟩ := exists_outerExact_interpolation N q'' (A + q * P + 1)
  obtain ⟨A₀, ε₁, hε₁, hε₁', hA₀, hfirst⟩ := exists_first_power q Λ hΛ (A₂ + 1)
  have hK₂₀ : 0 < K₂ := zero_lt_one.trans_le hK₂
  have hK₃₀ : 0 < K₃ := zero_lt_one.trans_le hK₃
  have hNp : (0 : ℝ) < N + 1 := by positivity
  refine ⟨A₀, min (min ε₁ (1 / 4)) (min (min K₂⁻¹ K₃⁻¹) (1 / (N + 1) : ℝ)), by positivity, ?_⟩
  intro L a b ν p h G₁ G₂ ε J hε hε₀ hQ hJ ha hab hb H hh hne h₁ h₂ hhp hp₁ hp₂ hheight hbound hinit
    w hw t ht θ
  have hεa : ε < ε₁ := hε₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ 1 / 4 := hε₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hinv {K : ℝ} (hK : 0 < K) (h : ε ≤ K⁻¹) : K ≤ ε⁻¹ := (le_inv_comm₀ hK hε).mpr h
  have hKε₂ : K₂ ≤ ε⁻¹ := hinv hK₂₀ (hε₀.le.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have hKε₃ : K₃ ≤ ε⁻¹ := hinv hK₃₀ (hε₀.le.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have hNε : (N : ℝ) * ε < 1 := by
    have h : ε < 1 / (N + 1) := hε₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hNp] at h
    linarith only [h, hε]
  have hε' : ε ≤ 1 := hεb.trans (by norm_num)
  have h2ε : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos hε]
    exact hεb.trans (by norm_num)
  have ha₀ : 0 < a := (pow_pos hε 2).trans_le ha
  have hab' : a < b := by linarith only [hab, hε]
  let d : Phys → ℝ := fun q ↦ G₁ q - G₂ q
  have hds : ContDiff ℝ (N + 2 : ℕ) d := h₁.sub h₂
  have hdp : DampingPeriodic d := fun t θ y ↦
    ⟨congrArg₂ (· - ·) (hp₁ t θ y).1 (hp₂ t θ y).1, congrArg₂ (· - ·) (hp₁ t θ y).2 (hp₂ t θ y).2⟩
  have hdw (w : List MixedLetter) (hw : w.length ≤ N + 2) (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles)
      (y : UnitSphere) (hy : ε * J * ‖(y : Space) - p‖ < 17) :
      ‖dampingAmbientWord J d w (outerExactLift h (t, (θ, (y : Space))))‖ ≤ 2 * (ε ^ q)⁻¹ := by
    rw [congrFun (dampingAmbientWord_sub J h₁ h₂ w hw) _]
    have h := hbound w hw t ht θ y hy
    exact (norm_sub_le _ _).trans ((add_le_add h.1 h.2).trans_eq (two_mul _).symm)
  have h2le : ((2 : ℕ) : ℕ∞ω) ≤ (N + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ N + 2)
  have hrate := hfirst hε hεa hQ hJ ha hab' hb H hh (h₁.of_le h2le) (h₂.of_le h2le) hhp hp₁ hp₂
    (fun w h₀ h₁ ↦ hheight w h₀ (by omega)) (fun w hw ↦ hdw w (by omega)) hinit
  -- The difference itself along the graphs.
  let F : Phys → ℝ := fun z ↦ d (outerExactLift h z)
  have hhn {m : ℕ} : ContDiff ℝ m h := hh.of_le (by exact_mod_cast le_top)
  have hFs : ContDiff ℝ (N + 1 : ℕ) F :=
    (hds.of_le (by exact_mod_cast Nat.le_succ (N + 1))).comp (contDiff_outerExactLift hhn)
  have hFp : DampingPeriodic F := periodic_lift hhp hdp
  have hd₁ : ContDiff ℝ 1 d := hds.of_le (by exact_mod_cast (by omega : 1 ≤ N + 2))
  have hF₁ : ContDiff ℝ 1 F := hFs.of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have hFsmall (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (y : UnitSphere)
      (hy : ε * J * ‖(y : Space) - p‖ < 1) : |F (t, (θ, (y : Space)))| ≤ ε ^ A₂ := by
    have hy' : ε * J * ‖(y : Space) - p‖ < 17 := by linarith only [hy]
    have hder (s : ℝ) : HasDerivAt (fun s ↦ F (s, (θ, (y : Space))))
        (dampingAmbientWord J F [none] (s, (θ, (y : Space)))) s := by
      have hc : HasDerivAt (fun s ↦ ((s, (θ, (y : Space))) : Phys)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
      exact ((hF₁.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hc
    have hle (s : ℝ) (hs : s ∈ Icc a b) : ‖dampingAmbientWord J F [none] (s, (θ, (y : Space)))‖ ≤
        ε ^ (A₂ + 1) := by
      have h₁ : dampingAmbientWord J F [none] (s, (θ, (y : Space))) = _ :=
        lift_time (Q := J) (hh.of_le (by simp)) hd₁ _
      have hsp : dampingAmbientWord J h [none] (s, (θ, (y : Space))) ∈ Icc (-2) (-(1 / 2 : ℝ)) :=
        H.speed s hs θ y hy'
      have hr := hrate s hs θ y hy
      have hr' : |2 * dampingAmbientWord J d [none] (outerExactLift h (s, (θ, (y : Space))))| ≤ ε ^ (A₂ + 1) := hr
      rw [abs_mul, abs_two] at hr'
      have hsp' : |dampingAmbientWord J h [none] (s, (θ, (y : Space)))| ≤ 2 :=
        abs_le.mpr ⟨hsp.1, by linarith only [hsp.2]⟩
      rw [h₁, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hsp' (abs_nonneg _)).trans hr'
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b) (C := ε ^ (A₂ + 1))
      (fun s _ ↦ (hder s).hasDerivWithinAt) (fun s hs ↦ hle s (Ico_subset_Icc_self hs)) t ht
    have hi : |F (a, (θ, (y : Space)))| ≤ ε ^ (A₂ + 1) :=
      (hinit [] zero_le_one θ y hy').trans (pow_le_pow_of_le_one hε.le hε' hA₀)
    have hpA : 0 < ε ^ (A₂ + 1) := pow_pos hε _
    have ht' : ε ^ (A₂ + 1) * (t - a) ≤ ε ^ (A₂ + 1) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [ht.2, hb, ha₀]) hpA.le
    rw [Real.norm_eq_abs] at h
    have h' : |F (t, (θ, (y : Space)))| ≤ |F (t, (θ, (y : Space))) - F (a, (θ, (y : Space)))| +
        |F (a, (θ, (y : Space)))| := by
      have := abs_add_le (F (t, (θ, (y : Space))) - F (a, (θ, (y : Space)))) (F (a, (θ, (y : Space))))
      rwa [sub_add_cancel] at this
    calc _ ≤ 3 * ε ^ (A₂ + 1) := by linarith only [h', h, ht', hi]
      _ = (3 * ε) * ε ^ A₂ := by ring
      _ ≤ 1 * ε ^ A₂ := mul_le_mul_of_nonneg_right (by linarith only [hεb]) (by positivity)
      _ = _ := one_mul _
  -- All words along the graphs.
  have hqi : 1 ≤ (ε ^ q)⁻¹ := (one_le_inv₀ (pow_pos hε q)).mpr (pow_le_one₀ hε.le hε')
  have hFw (w : List MixedLetter) (hw : w.length ≤ N + 1) (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles)
      (y : UnitSphere) (hy : ε * J * ‖(y : Space) - p‖ < 1) :
      |dampingAmbientWord J F w (t, (θ, (y : Space)))| ≤ (ε ^ q'')⁻¹ := by
    have hy' : ε * J * ‖(y : Space) - p‖ < 17 := by linarith only [hy]
    refine (hrestrict hqi hh (fun p h₀ h₁ ↦ hheight p h₀ (by omega) t ht θ y hy')
      ((hds.of_le (by exact_mod_cast Nat.le_succ (N + 1))).contDiffAt)
      (fun p hp ↦ hdw p (by omega) t ht θ y hy') w hw).trans ?_
    calc K₂ * (ε ^ q)⁻¹ ^ (N + 1) * (2 * (ε ^ q)⁻¹) ≤ ε⁻¹ * (ε ^ q)⁻¹ ^ (N + 1) * (ε⁻¹ * (ε ^ q)⁻¹) := by gcongr
      _ = _ := by
        simp only [q'']
        rw [inv_pow, ← mul_inv, ← mul_inv, ← mul_inv, ← pow_mul]
        congr 1
        ring
  have hslab (w : List MixedLetter) (hw : w.length ≤ N) :
      |dampingAmbientWord J F w (t, (θ, (p : Space)))| ≤ ε ^ (A + q * P + 1) :=
    hinter (r := 1) (p := p) hε hεb hJ hab hFs hFp hFsmall hFw w hw t ht θ p (by
      rw [sub_self, norm_zero, mul_zero]
      linarith only [hNε])
  have hp17 : ε * J * ‖(p : Space) - p‖ < 17 := by
    rw [sub_self, norm_zero, mul_zero]
    norm_num
  have hspeed := H.speed t ht θ p hp17
  have hhalf : 1 / 2 ≤ |dampingAmbientWord J h [none] (t, (θ, (p : Space)))| := by
    have h : dampingAmbientWord J h [none] (t, (θ, (p : Space))) ≤ -(1 / 2) := hspeed.2
    rw [abs_of_nonpos (by linarith only [h])]
    linarith only [h]
  refine (hunlift (B := ε ^ (A + q * P + 1)) hqi hh hne hhalf
    (fun w h₀ h₁ ↦ hheight w h₀ (by omega) t ht θ p hp17)
      (hds.of_le (by exact_mod_cast (by omega : N ≤ N + 2))) hslab w hw).trans ?_
  calc K₃ * (ε ^ q)⁻¹ ^ P * ε ^ (A + q * P + 1) ≤ ε⁻¹ * (ε ^ q)⁻¹ ^ P * ε ^ (A + q * P + 1) := by gcongr
    _ = ε ^ A := by
      rw [inv_pow, ← pow_mul]
      field_simp
      ring

end NLW
