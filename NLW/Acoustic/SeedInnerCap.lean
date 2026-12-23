module

public import NLW.Acoustic.SeedInnerPoint
public import NLW.Acoustic.SeedInnerScalars
public import NLW.Acoustic.OuterExactLocalize
import NLW.Acoustic.OuterChartRefReact
import NLW.Acoustic.SeedInnerUniform
import all NLW.Acoustic.SeedInnerBack
import all NLW.Acoustic.SeedInnerMap
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The point bounds of the transition in a cap

Proposition 4.3, and Section 6.3, (6.9) for the transition: the point bounds `OuterExactPointBounds
.transition` in a cap for graphs and a comparison potential whose scalar functions are read from
families of the layer algebra. The hypotheses are the weighted bounds of the functions on the
section which are read from the families.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "E" => (ℝ × ℝ) × Space
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight
local notation "Bg" => FiniteAcousticBackground

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The families of the derivatives of the multiplier: one half of the derivative of the normalized
speed along the clock and in the three rotations. -/
@[expose] def seedInnerWeight (s : K → Lift → ℝ) (j : Fin 4) : K → Lift → ℝ :=
  Fin.cases (fun k q ↦ 1 / 2 * seedTaperDir (seedTaperTimeDir A.time) s k q)
    (fun j k q ↦ 1 / 2 * A.rot (j, j + 1) s k q) j

/-- Functions on the section which are read from the scalar families of a profile, with weighted
bounds at a point `x` over the sphere: the constant is `C₁`, the words of positive order of the time
coefficient gain `ε`, the time coefficient is at least `2 μ`, and those of the residual are at most
`σ`. -/
structure SeedInnerFunctions (i : ι) (I : Set ℝ) (J : ℝ) (b s R R₁ X : K → Lift → ℝ) (M : ℕ) (C₁ μ σ : ℝ)
    (fs fa fr fx : Phys → ℝ) (fb : Fin 3 → Phys → ℝ) (fw : Fin 4 → Phys → ℝ) (x : Phys) : Prop where
  speed : A.SeedInnerReading i I J s fs
  slope : ∀ j, A.SeedInnerReading i I J (A.rot (j, j + 1) b) (fb j)
  weight : ∀ j, A.SeedInnerReading i I J (A.seedInnerWeight s j) (fw j)
  time : A.SeedInnerReading i I J (SeedTaperGraph.seedInnerDensity A R b) fa
  reaction : A.SeedInnerReading i I J (A.seedInnerReaction b s R R₁) fr
  residual : A.SeedInnerReading i I J X fx
  speed_tame : OuterChartRefTame J 1 (A.eps i) 1 M C₁ fs x
  slope_tame : ∀ j, OuterChartRefTame J 1 (A.eps i) 1 M C₁ (fb j) x
  weight_tame : ∀ j, OuterChartRefTame J 1 (A.eps i) 1 M C₁ (fw j) x
  time_tame : OuterChartRefTame J 1 (A.eps i) (A.eps i) M C₁ fa x
  reaction_tame : OuterChartRefTame J 1 (A.eps i) 1 M C₁ fr x
  residual_tame : OuterChartRefTame J 1 (A.eps i) 1 M σ fx x
  time_lower : 2 * μ ≤ fa x

end SeedTaperAtlas

open SeedTaperAtlas

/-- Proposition 4.3, and Section 6.3, (6.9): the point bounds of the transition at `(r, θ, y)` in
the cap of a smooth retraction `ρ`. For every order `M` and power `q` there is `p₀`, and for `C₁ ≥
0` there are constants `C` and `Cr`. For `0 < μ ≤ 1 / 4`, `p ≥ p₀` and the accuracy `a` there are
`N` and `ε₀` as follows. Let `ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1` and `ε⁻¹ ≤ J`, and let `P` be a
profile over the radii `r ∈ I` for a smooth height `h` with nonzero rate and a smooth potential `G`.
The velocity is at least `3 / 4` over `I`, the scalar functions satisfy `SeedInnerFunctions` at the
retracted point with the constant `C₁`, the lower bound `2 μ` of the time coefficient and the size
`ε ^ (a + M + 4)` of the residual, and the words of the background of the outgoing normalization at
`(ε² r, θ, y)` through order `M` are at most `ε ^ (-q)`. Then the point bounds hold with the lower
bound `μ` of the time matrix, the transport constant `Cr` and the residual `ε ^ a`. -/
theorem exists_seedInner_cap_pointBounds {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r₀ : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r₀) (Ω : Angles) (M q : ℕ) :
    ∃ p₀ : ℕ, ∀ C₁ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ Cr ≥ (0 : ℝ), ∀ μ > (0 : ℝ), μ ≤ 1 / 4 → ∀ p ≥ p₀, ∀ a : ℕ, ∃ N : ℕ,
      ∃ ε₀ > (0 : ℝ), ∀ {ι K : Type*} (A : SeedTaperAtlas ι K) {i : ι} {I : Set ℝ} {J L α : ℝ} {h G : Phys → ℝ}
        {b s R R₁ X : K → Lift → ℝ} {fs fa fr fx : Phys → ℝ} {fb : Fin 3 → Phys → ℝ} {fw : Fin 4 → Phys → ℝ} {r : ℝ}
        {θ : Angles} {y : UnitSphere}, A.eps i < ε₀ → |α| ≤ A.eps i ^ N → |L| ≤ 1 → (A.eps i)⁻¹ ≤ J →
      A.SeedInnerProfile i I J L Ω h G b s R R₁ X → ContDiff ℝ ∞ h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      ContDiff ℝ ∞ G → (∀ k, A.base k = i → ∀ q ∈ A.dom k, q.1.1 ∈ I → 3 / 4 ≤ R k q) → r ∈ I →
      A.SeedInnerFunctions i I J b s R R₁ X M C₁ μ (A.eps i ^ (a + M + 4)) fs fa fr fx fb fw
        (r, (θ, (ρ (y : Space) : Space))) →
      (∀ w : List MixedLetter, w.length ≤ M →
        ‖outerExactCapWord .outgoing (A.eps i) J Ω h G pole ρ (A.eps i ^ 2 * r, (θ, (y : Space))) w‖ ≤ (A.eps i ^ q)⁻¹) →
      OuterExactPointBounds .transition M C μ (A.eps i ^ p)⁻¹ 1 (A.eps i) 1 (A.eps i ^ p) (A.eps i ^ a) μ Cr (A.eps i) α L J Ω
        (outerExactCapWord .transition (A.eps i) J Ω (outerExactTransitionHeight (A.eps i) h) G pole ρ
          (r, (θ, (y : Space)))) := by
  obtain ⟨p₀, hpt⟩ := exists_seedInner_pointBounds Ω M q
  obtain ⟨κ, hκ, hret⟩ := exists_seedInner_tame_retract hρ M
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  refine ⟨p₀, fun C₁ hC₁ ↦ ?_⟩
  have hD : 0 ≤ κ * C₁ := mul_nonneg hκ₀ hC₁
  obtain ⟨C, hC, hpt⟩ := hpt (κ * C₁) hD
  refine ⟨C, hC, 6 * (κ * C₁) + 1, by positivity, fun μ hμ hμ₁ p hp a ↦ ?_⟩
  obtain ⟨N, ε₁, hε₁₀, hpt⟩ := hpt μ hμ hμ₁ p hp a
  let c := 2 ^ M * ((1 + κ * C₁) * κ) + 1
  refine ⟨N, min ε₁ (min (1 / (2 * (κ * C₁ + 1))) (1 / c)), by positivity, ?_⟩
  intro ι K A i I J L α h G b s R R₁ X fs fa fr fx fb fw r θ y hεm hα hL hJ P hh hrate hG hR hr Fu hbq
  have hε : 0 < A.eps i := A.eps_pos i
  set ε := A.eps i with hεd
  have hε₁ : ε ≤ 1 := A.eps_le_one i
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hεm₂ := (hεm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hεm₃ := (hεm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hεC : ε * (κ * C₁) ≤ 1 / 2 := by
    have h₁ := (le_div_iff₀ (by positivity)).mp hεm₂
    linarith only [h₁, hε]
  have hεc : ε * c ≤ 1 := (le_div_iff₀ (by positivity)).mp hεm₃
  have hJ₁ : 1 ≤ J := ((one_le_inv₀ hε).mpr hε₁).trans hJ
  let e : ℝ × E := (r, (θ, (y : Space)))
  let x₀ : Phys := (r, (θ, (ρ (y : Space) : Space)))
  let T : ℝ × E → ℝ × E := outerSlowRetract ρ
  -- The background of the outgoing normalization in the parameter `r`.
  let F : ℝ × E → Bg := fun z ↦ outerExactCapBackground .outgoing ε J Ω h G pole ρ (ε ^ 2 * z.1, z.2)
  have hB : ContDiff ℝ ∞ (outerExactCapBackground .outgoing ε J Ω h G pole ρ) :=
    contDiff_outerExactCapBackground hε.ne' hh hG hrate hρ hcap
  have hFe : F = outerExactCapBackground .outgoing ε J Ω h G pole ρ ∘ seedInnerClock hε.ne' :=
    funext fun z ↦ by rw [Function.comp_apply, seedInnerClock_apply]
  have hF : ContDiff ℝ ∞ F := by
    rw [hFe]
    exact hB.comp (seedInnerClock hε.ne').contDiff
  -- The scalar functions near the point.
  have hsc : ∀ z : ℝ × E, z.1 ∈ I → OuterChartRefGeometry (F z) ∧ (F z).1.1.1.1 = 1 + ε * fs (T z) ∧
      3 / 4 ≤ (F z).2.1.1.1 ∧ (∀ j, outerChartRefSlopeOf (F z) j = ε ^ 2 * fb j (T z)) ∧
      (ε ^ 2)⁻¹ * outerChartRefTimeOf ε (F z) = fa (T z) ∧ outerChartRefReactionOf ε (F z) = fr (T z) ∧
      (∀ j, (F z).1.2.1.1 j = fw j (T z)) ∧ outerChartRefResidualOf L (F z) = fx (T z) := by
    intro z hz
    have hv₁ := mem_sphere_zero_iff_norm.mp (ρ z.2.2).2
    obtain ⟨k, hk, hzk⟩ := exists_mem_seedInnerDom (A := A) i hz z.2.1
      (norm_ne_zero_iff.mp (hv₁.trans_ne one_ne_zero))
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := P.scalars hk hzk hv₁
    have hq : A.seedInnerChart k (z.1, (z.2.1, (ρ z.2.2 : Space))) ∈ A.dom k := by
      refine seedInnerChart_mem (fun r hr ↦ ?_) hzk
      rw [A.lo_eq, hk]
      exact ⟨by linarith only [(P.height.subset hr).1], by linarith only [(P.height.subset hr).2]⟩
    have hRz : 3 / 4 ≤ R k (A.seedInnerChart k (z.1, (z.2.1, (ρ z.2.2 : Space)))) := hR k hk _ hq hz
    have hvel : outerChartRefVelocity J h G (ε ^ 2 * z.1, (z.2.1, (ρ z.2.2 : Space))) ≠ 0 := by
      have h₁ : outerChartRefVelocity J h G (ε ^ 2 * z.1, (z.2.1, (ρ z.2.2 : Space))) = _ := p₂
      rw [h₁]
      exact ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hRz).ne'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := outerChartRef_capBackground (Ω := Ω) hε.ne' hh hG hrate pole (ρ z.2.2)
      (hcap z.2.2) (ε ^ 2 * z.1) z.2.1 hvel
    refine ⟨c₁, ?_, ?_, fun j ↦ ?_, ?_, ?_, fun j ↦ ?_, ?_⟩
    · exact c₂.trans (p₁.trans (congrArg (fun a ↦ 1 + ε * a) (Fu.speed.reads k hk _ hzk hv₁).symm))
    · exact hRz.trans_eq (p₂.symm.trans c₃.symm)
    · exact (c₄ j).trans ((p₃ j).trans (congrArg (fun a ↦ ε ^ 2 * a) ((Fu.slope j).reads k hk _ hzk hv₁).symm))
    · refine (congrArg (fun a ↦ (ε ^ 2)⁻¹ * a) c₅).trans (p₄.trans ?_)
      exact (Fu.time.reads k hk _ hzk hv₁).symm
    · exact c₆.trans (p₅.trans (Fu.reaction.reads k hk _ hzk hv₁).symm)
    · refine Eq.trans ?_ ((Fu.weight j).reads k hk _ hzk hv₁).symm
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact c₇.trans p₆
      · exact (c₈ j).trans (p₇ j)
    · exact (c₉ L).trans (p₈.trans (Fu.residual.reads k hk _ hzk hv₁).symm)
  have hnear : ∀ᶠ z in 𝓝 e, z.1 ∈ I := continuous_fst.continuousAt.eventually (P.height.isOpen.mem_nhds hr)
  have ret {f : Phys → ℝ} {η C₂ : ℝ} (hη : 0 ≤ η) (hf : ContDiff ℝ ∞ f) (ht : OuterChartRefTame J 1 ε η M C₂ f x₀) :
      OuterChartRefTame J 1 ε η M (κ * C₂) (fun z ↦ f (T z)) e := hret hJ₁ hε hε₁ hη hf r θ y ht
  have ts := ret zero_le_one Fu.speed.smooth Fu.speed_tame
  have ta := ret hε.le Fu.time.smooth Fu.time_tame
  have tr := ret zero_le_one Fu.reaction.smooth Fu.reaction_tame
  have tx := ret zero_le_one Fu.residual.smooth Fu.residual_tame
  have hv (z : ℝ × E) (hz : z.1 ∈ I) := hsc z hz
  have hAw : OuterChartRefTame J 1 ε ε M (κ * C₁) (fun z ↦ (ε ^ 2)⁻¹ * outerChartRefTimeOf ε (F z)) e :=
    ta.congr (hnear.mono fun z hz ↦ (hv z hz).2.2.2.2.1)
  have hAt : OuterChartRefTame J 1 ε 1 M (κ * C₁) (fun z ↦ outerChartRefTimeOf ε (F z)) e := by
    have h₁ := ((hAw.const_mul (ε ^ 2)).mono (D := κ * C₁) hε.le (by
      rw [abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_of_le_one_left hD (pow_le_one₀ hε.le hε₁))).weaken hε₁
    exact h₁.congr (Eventually.of_forall fun z ↦ (mul_inv_cancel_left₀ (pow_ne_zero 2 hε.ne') _).symm)
  have hS : OuterChartRefScalars J 1 ε 1 M ε (κ * C₁) (fun z ↦ outerChartRefTimeOf ε (F z)) (fun z ↦ (F z).1.1.1.1)
      (fun z ↦ outerChartRefSlopeOf (F z)) (fun z ↦ (F z).1.2.1.1) (fun z ↦ fs (T z)) (fun j z ↦ fb j (T z)) e :=
    ⟨hAt, hnear.mono fun z hz ↦ (hv z hz).2.1, ts, fun j ↦ hnear.mono fun z hz ↦ (hv z hz).2.2.2.1 j,
      fun j ↦ ret zero_le_one (Fu.slope j).smooth (Fu.slope_tame j), fun j ↦
        (ret zero_le_one (Fu.weight j).smooth (Fu.weight_tame j)).congr
          (hnear.mono fun z hz ↦ (hv z hz).2.2.2.2.2.2.1 j)⟩
  have hcw : OuterChartRefTame J 1 ε 1 M (κ * C₁) (fun z ↦ outerChartRefReactionOf ε (F z)) e :=
    tr.congr (hnear.mono fun z hz ↦ (hv z hz).2.2.2.2.2.1)
  have hve := hv e hr
  have hspeed : |ε * fs (T e)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ts.value hε.le).trans hεC
  -- The residual.
  have hrw : ∀ w : List MixedLetter, w.length ≤ M → |dampingAmbientWord J
      (fun z ↦ -(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) w e| ≤ ε ^ (a + 3) := by
    intro w hw
    have h₁ : OuterChartRefTame J 1 ε 1 M (1 + κ * C₁) (fun z ↦ (F z).1.1.1.1) e :=
      hS.speed_tame hε hε₁ zero_le_one one_pos hε
    have h₂ := ((h₁.neg).mul tx one_pos hε zero_le_one le_rfl).congr (g := fun z ↦ -(F z).1.1.1.1 *
      outerChartRefResidualOf L (F z)) (hnear.mono fun z hz ↦ by
        beta_reduce
        rw [(hv z hz).2.2.2.2.2.2.2])
    have h₃ := h₂.all le_rfl w hw
    have hω : ε ^ M ≤ ω 1 ε w := by
      have h₄ : ∀ w : List MixedLetter, ε ^ w.length ≤ ω 1 ε w := by
        intro w
        induction w with
        | nil => exact le_rfl
        | cons l w ih =>
          rw [List.length_cons, pow_succ, mul_comm]
          rcases l with _ | l
          · exact mul_le_mul_of_nonneg_left ih hε.le
          · exact mul_le_mul hε₁ ih (by positivity) zero_le_one
      exact (pow_le_pow_of_le_one hε.le hε₁ hw).trans (h₄ w)
    have hεM : 0 < ε ^ M := pow_pos hε M
    have h₅ : ε ^ M * |dampingAmbientWord J (fun z ↦ -(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) w e| ≤
        ε ^ M * ε ^ (a + 3) := by
      refine (mul_le_mul_of_nonneg_right hω (abs_nonneg _)).trans (h₃.trans ?_)
      have h₆ : 2 ^ M * ((1 + κ * C₁) * (κ * ε ^ (a + M + 4))) = (2 ^ M * ((1 + κ * C₁) * κ) * ε) * (ε ^ M * ε ^ (a + 3)) := by
        rw [show a + M + 4 = M + (a + 3) + 1 by omega, pow_succ, pow_add]
        ring
      rw [h₆]
      refine mul_le_of_le_one_left (by positivity) ?_
      have h₇ : ε * c = 2 ^ M * ((1 + κ * C₁) * κ) * ε + ε := by
        change ε * (2 ^ M * ((1 + κ * C₁) * κ) + 1) = _
        ring
      linarith only [h₇, hεc, hε]
    exact le_of_mul_le_mul_left h₅ hεM
  have hbg : ∀ w : List MixedLetter, w.length ≤ M → ‖dampingAmbientWord J F w e‖ ≤ (ε ^ q)⁻¹ := by
    intro w hw
    have h₁ : dampingAmbientWord J F w e = ω 1 (ε ^ 2) w • outerExactCapWord .outgoing ε J Ω h G pole ρ
        (ε ^ 2 * r, (θ, (y : Space))) w := by
      rw [hFe, seedInner_word_clock hε.ne']
      beta_reduce
      rw [seedInnerClock_apply]
      rfl
    have h₂ : 0 < ω 1 (ε ^ 2) w := mixedWordWeight_pos one_pos (pow_pos hε 2) w
    have h₃ : ω 1 (ε ^ 2) w ≤ 1 := mixedWordWeight_le_one one_pos (pow_pos hε 2) le_rfl (pow_le_one₀ hε.le hε₁) w
    rw [h₁, norm_smul, Real.norm_of_nonneg h₂.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₃).trans (hbq w hw)
  have hmain := hpt (F := F) (e := e) hε hεm₁ hα hL hJ hF (hnear.mono fun z hz ↦ (hv z hz).1) hbg
    (by rw [hve.2.1]; linarith only [(abs_le.mp hspeed).1]) (by rw [hve.2.1]; linarith only [(abs_le.mp hspeed).2])
    hve.2.2.1 (by
      rw [hve.2.2.2.2.1]
      exact Fu.time_lower) hS hAw hcw hrw
  -- The background of the transition.
  have hword : outerExactCapWord .transition ε J Ω (outerExactTransitionHeight ε h) G pole ρ e =
      fun w ↦ seedInnerBackground ε (dampingAmbientWord J F w e) := by
    funext w
    let S : Bg →L[ℝ] Bg := ((seedInnerUndoEquiv hε.ne').symm : Bg →L[ℝ] Bg)
    have h₁ : outerExactCapBackground .transition ε J Ω (outerExactTransitionHeight ε h) G pole ρ = fun z ↦ S (F z) :=
      seedInner_capBackground_retract hε.ne' h G pole ρ
    change dampingAmbientWord J (outerExactCapBackground .transition ε J Ω (outerExactTransitionHeight ε h) G pole ρ) w e = _
    rw [h₁]
    exact congrFun (outerExactWord_clm S hF w) e
  rw [show ((r, (θ, (y : Space))) : ℝ × E) = e from rfl, hword]
  exact hmain

end NLW
