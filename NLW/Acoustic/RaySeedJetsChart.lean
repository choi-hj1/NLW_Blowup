module

public import NLW.Acoustic.RaySeedJetsWords
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.BaseFamilySeedEstLocal

import NLW.Acoustic.RaySeedActualShift
import NLW.Acoustic.RaySeedActualOuter
import all NLW.Acoustic.RaySeedActualShift
import all NLW.Acoustic.RaySeedActualOuter
import all NLW.Acoustic.OuterPhaseCollar
import all NLW.Acoustic.OuterDampingSeedBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of a field on the ball at a point of the section

Proposition 6.1 and Corollary 6.4. A field on the ball is read at the height `κ`, the time angles
and the unit direction by the map `dampingBallMap`. Its derivatives of order at most `k` in the
hyperbolic chart centered at the point bound its words of length at most `k` in the variables of the
section, with the rotations divided by `J`, where `J` is at least the radius of the null sphere. The
constant depends only on `k`, for `κ ≥ 1 / 2`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology Nat

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "Par" => ℝ × ℝ × ℝ × ℝ × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- The change from the chart of the section to the hyperbolic chart. -/
private def sectionShift (p : Par) (z : Phys) : Slow := (z.2.1, raySeedShift p (z.1, z.2.2))

private theorem sectionShift_zero (p : Par) : sectionShift p 0 = 0 := by
  change ((0 : Angles), raySeedShift p 0) = 0
  rw [raySeedShift_zero]
  rfl

/-- The derivatives of the change of charts at the center, uniformly in the parameters. -/
private theorem exists_sectionShift_bound (k : ℕ) : ∃ D ≥ (1 : ℝ), ∀ p ∈ raySeedShiftParams,
    ContDiffAt ℝ ∞ (sectionShift p) 0 ∧ ∀ i ≤ k, ‖iteratedFDeriv ℝ i (sectionShift p) 0‖ ≤ D := by
  have hK : IsCompact raySeedShiftParams := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))))
  have hs (p : Par) (hp : p ∈ raySeedShiftParams) :
      ContDiffAt ℝ ∞ (fun x : Par × Phys ↦ sectionShift x.1 x.2) (p, 0) := by
    let m : Par × Phys → Par × (ℝ × Space) := fun x ↦ (x.1, (x.2.1, x.2.2.2))
    let G : Par × (ℝ × Space) → Space := fun x ↦ raySeedShift x.1 x.2
    have hm : ContDiff ℝ ∞ m :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)
    have hm₀ : m (p, 0) = (p, 0) := Prod.ext rfl (Prod.ext rfl rfl)
    have hG : ContDiffAt ℝ ∞ G (m (p, 0)) := by
      rw [hm₀]
      exact contDiffAt_raySeedShift_joint hp
    have h₁ : ContDiffAt ℝ ∞ (G ∘ m) (p, 0) := hG.comp (p, 0) hm.contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun x : Par × Phys ↦ x.2.2.1) (p, 0) := contDiffAt_snd.snd.fst
    exact h₂.prodMk h₁
  choose A hA h using exists_raySeedJets_param_bound hK hs
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), A i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hA i),
    fun p hp ↦ ⟨(h 0 p hp).1, fun i hi ↦ ?_⟩⟩
  refine (h i p hp).2.trans ((Finset.single_le_sum (f := A) (fun i _ ↦ hA i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_)
  linarith only

/-- **The words of a field on the ball.** For every order `k` there is a constant `C`, which depends
only on `k`, with the following property. Let `α L ≤ 1 / 8`, `κ ≥ 1 / 2` and `α L κ < 1`, let `J` be
at least the radius of the null sphere, and let the field `f` on the ball be of class `C^k`. If at
the point with height `κ`, time angles `θ` and direction `u` the derivatives of `f` of order at most
`k` in the hyperbolic chart centered there are at most `σ`, then the function
`z ↦ f (dampingBallMap α L z)` of the variables of the section is of class `C^k` at the point, and
its words of length at most `k`, with the rotations divided by `J`, are there at most `C σ`. -/
theorem exists_raySeedJets_ball_word_le (k : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {α L κ J σ : ℝ} {f : Slow → ℝ}
    {θ : Angles} {u : UnitSphere}, 0 < α → 0 < L → α * L ≤ 1 / 8 → 1 / 2 ≤ κ → α * L * κ < 1 →
    nullSphereRadius (α * L) ≤ J → ContDiff ℝ k f →
    (∀ i ≤ k, ‖seedHyperbolicJet i f θ (Real.sinh (radialXi α L κ) • (u : Space))‖ ≤ σ) →
    ContDiffAt ℝ k (fun z : Phys ↦ f (dampingBallMap α L z)) (κ, (θ, (u : Space))) ∧
      ∀ w : List MixedLetter, w.length ≤ k →
        |dampingAmbientWord J (fun z : Phys ↦ f (dampingBallMap α L z)) w (κ, (θ, (u : Space)))| ≤
          C * σ := by
  obtain ⟨C, hC, hword⟩ := exists_raySeedJets_word_le k
  obtain ⟨D, hD, hshift⟩ := exists_sectionShift_bound k
  refine ⟨C * ((k ! : ℝ) * D ^ k), by positivity, ?_⟩
  intro α L κ J σ f θ u hα hL hαL hκ hκ₁ hJ₀ hf hσ
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hσ₀ : 0 ≤ σ := (norm_nonneg _).trans (hσ 0 (Nat.zero_le _))
  have hu : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu₀ : (u : Space) ≠ 0 := ne_zero_of_mem_unit_sphere u
  obtain ⟨hJ₁, hS, hT⟩ := raySeed_ratio_bounds hα hL hαL hκ hκ₁
  have hR : 0 < nullSphereRadius (α * L) := one_pos.trans_le hJ₁
  have hJ₂ : 1 ≤ J := hJ₁.trans hJ₀
  have hJ : 0 < J := one_pos.trans_le hJ₂
  set S := Real.sinh (radialXi α L κ)
  set T := Real.cosh (radialXi α L κ)
  let x : Space := S • (u : Space)
  let p : Par := (κ⁻¹, S / J, T / J, J⁻¹, (u : Space))
  have hratio {s : ℝ} (hs : s / nullSphereRadius (α * L) ∈ Icc (0 : ℝ) 4) :
      s / J ∈ Icc (0 : ℝ) 4 := by
    have hs₀ : 0 ≤ s := by
      have := mul_nonneg hs.1 hR.le
      rwa [div_mul_cancel₀ s hR.ne'] at this
    exact ⟨div_nonneg hs₀ hJ.le, (div_le_div_of_nonneg_left hs₀ hR hJ₀).trans hs.2⟩
  have hp : p ∈ raySeedShiftParams := by
    refine ⟨⟨by positivity, ?_⟩, hratio hS, hratio hT,
      ⟨by positivity, inv_le_one_of_one_le₀ hJ₂⟩, u.2⟩
    rw [inv_le_comm₀ hκ₀ two_pos]
    linarith only [hκ]
  obtain ⟨hs, hsb⟩ := hshift p hp
  let F : Phys → ℝ := fun z ↦ f (dampingBallMap α L z)
  let F₁ : Phys → ℝ := fun z ↦ F (z.1, (z.2.1, (sphereNormalize z.2.2 : Space)))
  have hF : ContDiffAt ℝ k F (κ, (θ, (u : Space))) :=
    hf.contDiffAt.comp _ ((contDiffAt_dampingBallMap hα hL hκ₀).of_le (by simp))
  have hF₁ : ContDiffAt ℝ k F₁ (κ, (θ, (u : Space))) := by
    have h₁ : ContDiffAt ℝ k
        (fun z : Phys ↦ ((z.1, (z.2.1, (sphereNormalize z.2.2 : Space))) : Phys))
        (κ, (θ, (u : Space))) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (ContDiffAt.comp
        (g := fun y : Space ↦ (sphereNormalize y : Space)) (f := fun z : Phys ↦ z.2.2)
          (κ, (θ, (u : Space))) ((contDiffAt_sphereNormalize hu₀).of_le (by simp))
            contDiffAt_snd.snd))
    refine ContDiffAt.comp (g := F) (κ, (θ, (u : Space))) ?_ h₁
    rwa [sphereNormalize_coe]
  -- The field in the hyperbolic chart.
  let g : Slow → ℝ := fun q ↦ seedBoostField x f ((θ, (0 : Space)) + q)
  have hg : ContDiff ℝ k g :=
    (contDiff_seedBoostField x (by simp) hf).comp (contDiff_const.add contDiff_id)
  have hgσ (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i g 0‖ ≤ σ := by
    change ‖iteratedFDeriv ℝ i (fun q ↦ seedBoostField x f ((θ, (0 : Space)) + q)) 0‖ ≤ σ
    rw [iteratedFDeriv_comp_add_left, add_zero]
    exact hσ i hi
  -- The two charts agree near the center.
  have hchart : (fun z : Phys ↦ F₁ (κ + z.1, (θ + z.2.1, (u : Space) + J⁻¹ • z.2.2))) =ᶠ[𝓝 0]
      g ∘ sectionShift p := by
    have hc₁ : ContinuousAt (fun z : Phys ↦ κ + z.1) 0 :=
      (continuous_const.add continuous_fst).continuousAt
    have hc₂ : ContinuousAt (fun z : Phys ↦ 1 + J⁻¹ * ⟪z.2.2, (u : Space)⟫_ℝ) 0 :=
      (continuous_const.add (continuous_const.mul
        (continuous_snd.snd.inner continuous_const))).continuousAt
    have h₂ : (0 : ℝ) < κ + (0 : Phys).1 := by rwa [Prod.fst_zero, add_zero]
    have h₃ : (0 : ℝ) < 1 + J⁻¹ * ⟪(0 : Phys).2.2, (u : Space)⟫_ℝ := by simp
    filter_upwards [hc₁.eventually (lt_mem_nhds h₂), hc₂.eventually (lt_mem_nhds h₃)] with z hz₂ hz₃
    change f (θ + z.2.1, Real.sinh (radialXi α L (κ + z.1)) •
      (sphereNormalize ((u : Space) + J⁻¹ • z.2.2) : Space)) =
        f (θ + z.2.1, joinedHyperboloidBoost (0 + raySeedShift p (z.1, z.2.2)) (-x))
    rw [zero_add, ← raySeedShift_eq_boost hα hL hκ₀ hz₂ hu hz₃, joinedHyperboloidBoost_neg_inverse]
  refine ⟨hF, fun w hw ↦ ?_⟩
  have hB (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i
      (fun z : Phys ↦ F₁ (κ + z.1, (θ + z.2.1, (u : Space) + J⁻¹ • z.2.2))) 0‖ ≤
        (k ! : ℝ) * σ * D ^ k := by
    rw [(hchart.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
    have h₁ := comp_bound (g := g) (f := sectionShift p) (x := (0 : Phys)) (n := i)
      (C := σ) (D := D)
      (hg.contDiffAt.of_le (by exact_mod_cast hi)) (hs.of_le (by simp))
      (fun j hj ↦ by rw [sectionShift_zero]; exact hgσ j (hj.trans hi))
      (fun j h₁ hj ↦ (hsb j (hj.trans hi)).trans (le_self_pow₀ hD (Nat.one_le_iff_ne_zero.mp h₁)))
    refine h₁.trans ?_
    have hfac : (i ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hi
    have hpow : D ^ i ≤ D ^ k := pow_le_pow_right₀ hD hi
    gcongr
  have h := hword hJ₂ hF₁ (by positivity) hB w hw
  rw [raySeedJets_word_unit hF J hw] at h
  exact h.trans_eq (by ring)

end NLW
