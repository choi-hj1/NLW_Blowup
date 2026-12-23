module

public import NLW.Acoustic.OuterExactSlowRead
public import NLW.Acoustic.OuterExactModelClose
public import NLW.Acoustic.OuterSlowEntryWords
public import NLW.Acoustic.OuterSlowPoint
public import NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterExactSlowRead
import all NLW.Acoustic.OuterExactSlowWord
import all NLW.Acoustic.OuterExactModel
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterSlowCap
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient estimates for a smooth reference read from its velocity

(6.9) (Section 6.3) on the slow disks, for a smooth comparison function `f` independent of the
angles, at one point. The function need not solve the leading equation: its residual is assumed
small in the words through order `M` at the point, and its velocity satisfies the weighted bounds of
Lemma 4.7 there.

The results summarized here hold under the hypotheses of `exists_outerExact_slow_pointBounds`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The velocity and its radial derivative read from the background of a smooth function which
does not depend on the angles. -/
private theorem background_velocity {ε J c₀ : ℝ} (Ω : Angles) {height f : Phys → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfa : ∀ (κ : ℝ) (θ θ' : Angles) (x : Space), f (κ, (θ, x)) = f (κ, (θ', x))) {pole : UnitSphere}
    {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (z : ℝ × E) :
    let B := outerExactCapBackground .outgoing ε J Ω height f pole ρ z
    let v := fun p : ℝ × Space ↦ outerExactSlowVelocity ε c₀ f (p.1, (ρ p.2 : Space))
    let σ := z.1 + (1 + ε ^ 2 * c₀ - z.1 - B.1.1.1.2)
    σ = roundSlowPacketTime ε c₀ (height (z.1, z.2.1, (ρ z.2.2 : Space))) ∧
      B.2.1.1.1 = v (σ, z.2.2) ∧ B.2.1.2 0 = -fderiv ℝ v (σ, z.2.2) (1, 0) := by
  intro B v σ
  set κ := height (z.1, z.2.1, (ρ z.2.2 : Space)) with hκdef
  have hσ : σ = roundSlowPacketTime ε c₀ κ := by
    change z.1 + (1 + ε ^ 2 * c₀ - z.1 - κ) = 1 + ε ^ 2 * c₀ - κ
    ring
  have hback : roundSlowPacketTime ε c₀ σ = κ := by rw [hσ, time_time]
  have hang (w : List MixedLetter) : dampingAmbientWord J f w (κ, (z.2.1, (ρ z.2.2 : Space))) =
      dampingAmbientWord J f w (κ, (0, (ρ z.2.2 : Space))) := word_angle hfa w _ _ _ _
  refine ⟨hσ, ?_, ?_⟩
  · have h₁ : B.2.1.1.1 = 2 * dampingAmbientWord J f [none] (κ, (z.2.1, (ρ z.2.2 : Space))) := by
      change 2 * acousticPhysicalProfileDifferential ε J Ω f (κ, (z.2.1, (ρ z.2.2 : Space))) ((1, 0), 0) = _
      simp [acousticPhysicalProfileDifferential, acousticPhysicalAngularProjection,
        acousticPhysicalProfileDirections]
      rfl
    rw [h₁, hang]
    change _ = 2 * fderiv ℝ f (roundSlowPacketTime ε c₀ σ, (0, (ρ z.2.2 : Space))) (1, 0)
    rw [hback]
    rfl
  · have h₃ : B.2.1.2 0 = 2 * fderiv ℝ (fderiv ℝ f) (κ, (z.2.1, (ρ z.2.2 : Space))) (1, 0) (1, 0) := by
      change 2 * acousticPhysicalProfileHessian ε J Ω f (κ, (z.2.1, (ρ z.2.2 : Space)))
        ((1, 0), 0) ((1, 0), 0) = _
      simp [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric,
        acousticPhysicalAngularProjection, acousticPhysicalProfileDirections]
      rfl
    have h₄ (θ : Angles) : fderiv ℝ (fderiv ℝ f) (κ, (θ, (ρ z.2.2 : Space))) (1, 0) (1, 0) =
        dampingAmbientWord J f [none, none] (κ, (θ, (ρ z.2.2 : Space))) :=
      (word_cons_none (Q := J) (hf.contDiffAt.of_le (by simp)) none).symm
    have hv : HasDerivAt (fun s ↦ v (s, z.2.2))
        (-(2 * fderiv ℝ (fderiv ℝ f) (κ, (0, (ρ z.2.2 : Space))) (1, 0) (1, 0))) σ := by
      have h₄ := hasDerivAt_radial hf (roundSlowPacketTime ε c₀ σ) (0, (ρ z.2.2 : Space))
      have h₅ : HasDerivAt (roundSlowPacketTime ε c₀) (-1) σ :=
        (hasDerivAt_id σ).const_sub (1 + ε ^ 2 * c₀)
      refine ((h₄.comp σ h₅).const_mul 2).congr_deriv ?_
      rw [hback]
      ring
    have hvs : ContDiff ℝ ∞ v := (contDiff_outerExactSlowVelocity (m := ∞) (by simpa using hf) ε c₀).comp
      (contDiff_fst.prodMk (hρ.comp contDiff_snd))
    have h₈ : HasDerivAt (fun s : ℝ ↦ (s, z.2.2)) ((1 : ℝ), (0 : Space)) σ :=
      (hasDerivAt_id σ).prodMk (hasDerivAt_const σ z.2.2)
    have hfv : HasFDerivAt v (fderiv ℝ v (σ, z.2.2)) (σ, z.2.2) :=
      (hvs.differentiable (by simp) (σ, z.2.2)).hasFDerivAt
    have h₇ := hfv.comp_hasDerivAt σ h₈
    rw [h₃, h₇.unique hv, neg_neg, h₄, h₄, hang]

/-- (6.9) on the slow disks for a smooth function `f` independent of the angles, at one point `(t,
θ, y)`, in the cap of a smooth retraction `ρ`. For every order `M` and power `q` there is `p₀`, for
every `C₀ ≥ 0` there is `C`, and for `p ≥ p₀` and `a₀` there are `N`, `ε₀` as follows. The velocity
of `f` at the slow time `σ` of the point has the weighted bounds with the constant `C₀`, it is
within `1 / 4` of one, and the time coefficient `1 / R - κ` is between `t / 4` and `4`. The words of
the background through order `M` are at most `ε ^ (-q)`, the geometry of the graph is flat up to `ε
^ N`, and the words of the residual of the leading equation at the point are at most `ε ^ (a₀ + 5)`.
Here `|α| ≤ ε ^ N`, `|ε² ℓ| ≤ 1`, `ε⁻¹ ≤ J`, `2 ε² ≤ t ≤ 3 / 2`, `s₀ ≤ t / 2` and the height has
nonzero speed. -/
theorem exists_outerExact_slow_pointBounds {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M q : ℕ) :
    ∃ p₀ : ℕ, ∀ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ p ≥ p₀, ∀ a₀ : ℕ, ∃ N : ℕ, ∃ ε₀ > (0 : ℝ),
      ∀ {ε α ℓ c₀ J t s₀ : ℝ} {height f : Phys → ℝ} {θ : Angles} {y : UnitSphere},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |ε ^ 2 * ℓ| ≤ 1 → ε⁻¹ ≤ J → 2 * ε ^ 2 ≤ t → t ≤ 3 / 2 → s₀ ≤ t / 2 →
      ContDiff ℝ ∞ height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) → ContDiff ℝ ∞ f →
      (∀ (κ : ℝ) (θ θ' : Angles) (x : Space), f (κ, (θ, x)) = f (κ, (θ', x))) →
      let κ := height (t, θ, (ρ (y : Space) : Space))
      let σ := roundSlowPacketTime ε c₀ κ
      let e : ℝ × E := (t, (θ, (y : Space)))
      let F := outerExactCapBackground .outgoing ε J Ω height f pole ρ
      let β := fun w ↦ dampingAmbientWord J F w e
      OuterSlowWordsAt ε C₀ J (M + 2) (outerExactSlowVelocity ε c₀ f) σ (ρ (y : Space)) →
      |outerExactSlowVelocity ε c₀ f (σ, (ρ (y : Space) : Space)) - 1| ≤ 1 / 4 →
      t / 4 ≤ outerSlowTimeEntry (F e) → outerSlowTimeEntry (F e) ≤ 4 →
      (∀ w, w.length ≤ M → |dampingAmbientWord J (fun z ↦ outerSlowModelEntry (ε ^ 2 * ℓ) (F z)) w e| ≤
        ε ^ (a₀ + 5)) →
      (∀ w, w.length ≤ M → ‖β w‖ ≤ (ε ^ q)⁻¹) →
      (∀ w, w.length ≤ M → ‖β w - outerSlowFlatWord β w‖ ≤ ε ^ N) →
      (∀ w, w.length ≤ M → |dampingAmbientWord J (fun z : ℝ × E ↦ 1 + ε ^ 2 * c₀ - z.1 -
        height (z.1, z.2.1, (ρ z.2.2 : Space))) w e| ≤ ε ^ N) →
      OuterExactPointBounds .outgoing M C (t / 8) (ε ^ p)⁻¹ (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) ε
        (ε ^ p) (ε ^ a₀) s₀ 1 ε α (ε ^ 2 * ℓ) J Ω β := by
  obtain ⟨p₀, hpoint⟩ := exists_outerSlow_pointBounds Ω M q
  obtain ⟨N₁, hentry⟩ := exists_outerSlow_entry_words M
  obtain ⟨Cρ, hCρ, hret⟩ := exists_outerSlowWordsAt_retract hρ (M + 2)
  refine ⟨p₀, fun C₀ hC₀ ↦ ?_⟩
  have hCC : 0 ≤ Cρ * C₀ := mul_nonneg (zero_le_one.trans hCρ) hC₀
  obtain ⟨C₁, hC₁, ε₁, hε₁₀, hentry⟩ := hentry (Cρ * C₀) hCC
  refine ⟨(1 + ‖Ω‖) * (C₁ + 2), by positivity, fun p hp a₀ ↦ ?_⟩
  obtain ⟨N₂, ε₂, hε₂₀, hε₂₅, hpoint⟩ := hpoint p hp (a₀ + 4) (Nat.le_add_left 4 a₀)
  refine ⟨N₁ + N₂ + 1, min ε₁ ε₂, lt_min hε₁₀ hε₂₀, ?_⟩
  intro ε α ℓ c₀ J t s₀ height f θ y hε hεm hα hL hJ ht ht₂ hs₀ hh hrate hf hfa κ σ e F β hvw hv₁ hA₁ hA₂
    hres hβq hβN hδ
  have hεm₂ := hεm.trans_le (min_le_right _ _)
  have hε₁ : ε ≤ 1 := (hεm₂.trans_le hε₂₅).le.trans (by norm_num)
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε.ne' hh hf hrate hρ hcap
  let v := fun p : ℝ × Space ↦ outerExactSlowVelocity ε c₀ f (p.1, (ρ p.2 : Space))
  have hu : ContDiff ℝ ∞ (outerExactSlowVelocity ε c₀ f) :=
    contDiff_outerExactSlowVelocity (m := ∞) (by simpa using hf) ε c₀
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_fst.prodMk (hρ.comp contDiff_snd))
  have hread := background_velocity (ε := ε) (J := J) (c₀ := c₀) Ω (height := height) (pole := pole) hf hfa hρ
  have hκ : ContDiff ℝ ∞ (fun z ↦ (F z).1.1.1.2) := hF.fst.fst.fst.snd
  have hσe : t + (1 + ε ^ 2 * c₀ - t - (F e).1.1.1.2) = σ := (hread e).1
  have hRe : (F e).2.1.1.1 = v (σ, (y : Space)) := by
    have h := (hread e).2.1
    rw [(hread e).1] at h
    exact h
  obtain ⟨hv₂, hv₃⟩ := abs_le.mp hv₁
  have hve : v (σ, (y : Space)) = outerExactSlowVelocity ε c₀ f (σ, (ρ (y : Space) : Space)) := rfl
  have hJ₁ : 1 ≤ J := (one_le_inv_iff₀.mpr ⟨hε, hε₁⟩).trans hJ
  have hwords := hret hε hε₁ hC₀ hJ₁ hu hvw
  have hFd : (F e).1.1.1.1 = (F e).1.1.1.1 := rfl
  obtain ⟨hAw, hcw⟩ := hentry (θ := θ) (y := y) (t := t) (R := fun z ↦ (F z).2.1.1.1)
    (H := fun z ↦ (F z).2.1.2 0) hε (hεm.trans_le (min_le_left _ _)) hv hκ
    (Eventually.of_forall fun z ↦ (hread z).2.1) (Eventually.of_forall fun z ↦ (hread z).2.2)
    (fun w hw ↦ (hδ w hw).trans (hpow (by omega)))
    (by rw [hσe, hve]; linarith only [hv₂]) (by rw [hσe, hve]; linarith only [hv₃]) (by rw [hσe]; exact hwords)
  have hspeed : |(F e).1.1.1.1 - 1| ≤ 1 / 2 := by
    have h₁ := hβN [] (Nat.zero_le _)
    have h₂ : outerSlowFlatWord β [] = outerSlowFlatten (F e) := outerSlowFlatWord_nil β
    rw [h₂] at h₁
    have h₃ : ‖(F e - outerSlowFlatten (F e)).1.1.1.1‖ ≤ ‖F e - outerSlowFlatten (F e)‖ :=
      (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_fst_le _).trans (norm_fst_le _)))
    have h₄ : (F e - outerSlowFlatten (F e)).1.1.1.1 = (F e).1.1.1.1 - 1 := by
      change (F e).1.1.1.1 - (0 + 1) = _
      rw [zero_add]
    rw [h₄] at h₃
    have h₅ : ε ^ (N₁ + N₂ + 1) ≤ 1 / 2 := (hpow (Nat.le_add_left 1 _)).trans (by
      rw [pow_one]
      exact (hεm₂.trans_le hε₂₅).le.trans (by norm_num))
    exact h₃.trans (h₁.trans h₅)
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hspeed
  have h := hpoint (J := J) (s := t / 2) (s₀ := s₀) (F := F) (e := e) hε hεm₂ (hα.trans (hpow (by omega)))
    hL hJ hC₁ (by linarith only [ht]) (by linarith only [ht₂]) hs₀ hF
    (fun z ↦ outerSlowFrame_capBackground pole (ρ z.2.2) (hcap z.2.2) _) hβq (by linarith only [hd₁])
    (by linarith only [hd₂]) (by rw [hRe, hve]; linarith only [hv₂]) (by linarith only [hA₁]) hA₂
    (fun w hw ↦ (hβN w hw).trans (hpow (by omega))) hAw hcw hres
  rw [show t / 2 / 4 = t / 8 by ring] at h
  exact { h with residual := fun w hw ↦ (h.residual w hw).trans (hpow (Nat.le_add_right a₀ 4)) }

end NLW
