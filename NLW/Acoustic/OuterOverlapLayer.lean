module

public import NLW.Acoustic.OuterOverlapSides
import NLW.Acoustic.OuterExactOverlap
public import NLW.Acoustic.SeedInnerActual
public import NLW.Acoustic.SeedInnerFamilies
public import NLW.Acoustic.SeedInnerHeight
public import NLW.Acoustic.SeedInnerPotentialWord
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.OuterExactTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition approximation as a piece of the comparison

Proposition 4.3 and Section 6.3. The comparison potential of the transition is the inward potential
plus the layer potential. For `0 < r < hi - 5 / 2`, `s = ε² r`, it satisfies at the points of the
graphs the bounds of the energy estimate for two approximate solutions of the leading equation,
under the hypotheses of `exists_outerOverlap_layer`. The bound of the height derivative of its
velocity depends on the bounds of the traces at `κ = 1` and on the right end `hi` of the interval,
but not on the history.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

open SeedTaperAtlas

/-- The velocity of the transition approximation is between `3 / 4` and `5 / 4` for small `ε`. -/
private theorem exists_velocity_mem {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ}
    {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (S.layer M hi ε₀ hM hhi hε₀).Good w) : ∃ t > (0 : ℝ), ∀ k : {k // S.eps (S.base k) ≤ ε₀}, S.eps (S.base k.1) ≤ t →
      ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, hs.graph.outerChartVel w k q ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  let A := S.layer M hi ε₀ hM hhi hε₀
  let v : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ hs.coeff.velocity k q -
    A.eps (A.base k) * (hs.coeff.root k q * A.one w k q)
  have hv : A.Good v := hs.coeff.velocity_good.sub ((Good.eps A).mul (hs.coeff.root_good.mul hw.one))
  obtain ⟨C, hC, b, hb⟩ := (hv.1 0).exists_abs_le
  obtain ⟨t, ht, hsmall⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ (4 * C) b
  refine ⟨t, ht, fun k hk q hq ↦ ?_⟩
  have h₁ := hsmall (A.base k) hk q.1.1 (by rw [← A.lo_eq]; exact hq.1.1.1) hq.1.1.2
  have h₂ := mul_le_mul_of_nonneg_left (hb k q hq) (A.eps_pos (A.base k)).le
  have h₃ : hs.graph.outerChartVel w k q = 1 + A.eps (A.base k) * v k q := by
    change 1 + _ * _ - _ ^ 2 * _ = 1 + _ * (_ - _ * _)
    ring
  have h₄ : |A.eps (A.base k) * v k q| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (A.eps_pos _)]
    refine h₂.trans ?_
    change S.eps (S.base k.1) * (4 * C * (1 + hi - q.1.1) ^ b) ≤ 1 at h₁
    change S.eps (S.base k.1) * (C * (1 + hi - q.1.1) ^ b) ≤ 1 / 4
    linarith only [h₁]
  rw [h₃]
  exact ⟨by linarith only [(abs_le.mp h₄).1], by linarith only [(abs_le.mp h₄).2]⟩

/-- The frequencies in the angles of period one. -/
theorem outerOverlap_clock_eq (N : ℕ) : (2 * Real.pi) • outerGlobalClock N =
    (1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ)) := by
  have h : 2 * Real.pi ≠ 0 := by positivity
  rw [outerGlobalClock, smul_smul, mul_inv_cancel₀ h, one_smul, Nat.cast_mul, Nat.cast_ofNat]
  rfl

/-- The change zero of the radius. -/
theorem outerOverlap_small_zero {ι K : Type*} (A : SeedTaperAtlas ι K) : A.SeedInnerSmall fun _ _ ↦ 0 :=
  ⟨Good.const A 0, fun k q _ ↦ by rw [mul_zero, abs_zero]; exact zero_le_one, fun k q hq ↦ by
    change q.1.1 + _ * 0 ∈ _
    rw [mul_zero, add_zero]
    exact hq.1.1⟩

/-- Families read at the unchanged radius. -/
theorem outerOverlap_shift_zero {ι K : Type*} (A : SeedTaperAtlas ι K) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    A.seedInnerShift (fun _ _ ↦ 0) F k q = F k q := by
  have h : seedTaperGraphMap (A.seedInnerRadius (fun _ _ ↦ (0 : ℝ)) k) q = q := by
    change (((q.1.1 + _ * 0 : ℝ), q.1.2), q.2) = q
    rw [mul_zero, add_zero]
  exact congrArg (F k) h

/-- Section 4.1, (4.8), for `0 < r < hi - 5 / 2`. Let a smooth periodic height be over the sphere,
for these `r`, the graph height with some correction `e`. For small `ε` it is read, in the parameter
`r = s / ε²`, from the moving graphs of the layer construction. The correction does not matter for
`r > 0`. Moreover the left end of the logarithmic interval is below `-5 / 2`. -/
theorem SeedTaperHistory.exists_outerOverlap_reading {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ}
    (H : SeedTaperHistory hN hΛ aStar d₀ r₀) {T : SeedTaperTraces H.family.atlas} (hTo : T.outgoing = H.family.outgoing)
    {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
      ∀ {Hs : Angles × Space → ℝ}, SeedTaperHistory.OuterExactQuietLink T i.1 Hs → ∀ {J : ℝ}, i.1.eps * J = i.1.radius →
      ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
      (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
        outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
          (i.1.eps ^ 2 * r, θ, (y : Space))) →
      (H.family.atlas.layer M hi ε₀ hM hhi hε₀).left i + 5 / 2 < 0 ∧
      (H.family.atlas.layer M hi ε₀ hM hhi hε₀).SeedInnerReading i (Ioo 0 (hi - 5 / 2)) J
        (fun k q ↦ 1 + (H.family.atlas.layer M hi ε₀ hM hhi hε₀).eps
          ((H.family.atlas.layer M hi ε₀ hM hhi hε₀).base k) ^ 2 *
            (H.family.atlas.layer M hi ε₀ hM hhi hε₀).seedInnerShift (fun _ _ ↦ 0) (T.rise ε₀) k q)
              (outerExactTransitionHeight i.1.eps height) := by
  let 𝔸 := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  obtain ⟨e₆, he₆, hgraph⟩ := H.exists_seedInner_graphHeight_eq hN (by omega) hTo hs hη
  refine ⟨min e₆ (Real.exp (-(3 / M))), by positivity, ?_⟩
  intro i hi' Hs hlink J hJ height e hh hhp heq
  have hi₆ := hi'.trans (min_le_left _ _)
  have hi₈ := hi'.trans (min_le_right _ _)
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hleft : 𝔸.left i + 5 / 2 < 0 := by
    have h₁ : 3 / M ≤ Real.log (i.1.eps)⁻¹ := by
      rw [Real.log_inv]
      have h₂ := Real.log_le_log hε hi₈
      rw [Real.log_exp] at h₂
      linarith only [h₂]
    have h₃ := mul_le_mul_of_nonneg_left h₁ hM.le
    rw [mul_div_cancel₀ _ hM.ne'] at h₃
    change -M * Real.log (i.1.eps)⁻¹ - 1 + 5 / 2 < 0
    linarith only [h₃]
  have hIs : Ioo 0 (hi - 5 / 2) ⊆ Ioo (𝔸.left i + 1) (hi - 1) := fun r hr ↦
    ⟨by linarith only [hr.1, hleft], by linarith only [hr.2]⟩
  refine ⟨hleft, ⟨fun k hk z hz hz₁ ↦ ?_, contDiff_outerExactTransitionHeight i.1.eps hh,
    periodic_outerExactTransitionHeight hhp, isOpen_Ioo, hIs, hJ⟩⟩
  have h₁ := heq z.1 hz.1 z.2.1 ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz₁⟩
  have h₂ := hgraph i hi₆ hlink e k hk z ⟨hIs hz.1, hz.2⟩ hz₁
  have h₃ : outerExactGraphCutoff i.1.eps (i.1.eps ^ 2 * z.1) = 0 := by
    unfold outerExactGraphCutoff
    refine Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr ?_)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.ne')]
    exact hz.1.1.le
  refine h₁.trans (h₂.trans ?_)
  rw [h₃, zero_mul, mul_zero, sub_zero, outerOverlap_shift_zero, hk]
  rfl

/-- The height derivative of the velocity from the reaction coefficient. -/
private theorem slope_le {e s R R₁ X C₁ C₂ : ℝ} (hs : |e * s| ≤ 1 / 2) (hR : R ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hF : |(1 + e * s) * (R₁ * R⁻¹ ^ 2 - 1 / 4 * X)| ≤ C₁) (hX : |X| ≤ C₂) : |R₁| ≤ 2 * (2 * C₁ + C₂) := by
  have h₁ : 1 / 2 ≤ 1 + e * s := by linarith only [(abs_le.mp hs).1]
  have hR₀ : 0 < R := by linarith only [hR.1]
  rw [abs_mul, abs_of_pos (by linarith only [h₁] : 0 < 1 + e * s)] at hF
  have h₂ : |R₁ * R⁻¹ ^ 2 - 1 / 4 * X| ≤ 2 * C₁ := by
    have := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (R₁ * R⁻¹ ^ 2 - 1 / 4 * X))
    linarith only [this, hF]
  have hX' := abs_le.mp hX
  have h₂' := abs_le.mp h₂
  have h₃ : |R₁ * R⁻¹ ^ 2| ≤ 2 * C₁ + C₂ :=
    abs_le.mpr ⟨by linarith only [h₂'.1, hX'.1, (abs_nonneg X).trans hX], by
      linarith only [h₂'.2, hX'.2, (abs_nonneg X).trans hX]⟩
  have h₄ : R₁ = R₁ * R⁻¹ ^ 2 * R ^ 2 := by
    field_simp
  have h₅ : R ^ 2 ≤ 2 := by nlinarith only [hR.1, hR.2]
  rw [h₄, abs_mul, abs_of_nonneg (sq_nonneg R)]
  calc _ ≤ (2 * C₁ + C₂) * 2 := mul_le_mul h₃ h₅ (sq_nonneg R) ((abs_nonneg _).trans h₃)
    _ = _ := by ring

/-- Proposition 4.3, for the actual histories, as one piece of the comparison of Section 6.3. The
bounds `B`, `c > 0` of the traces and the right end `hi` of the logarithmic interval give a number
`Λ₁`. Then the following are given: an accuracy `A` and an order `n`; a history `H` with `L₀ > 0`;
traces `T` with the inward and the outgoing potential of `H`, the bounds `B`, `c` and an inward
residual of order `m' ≥ A + 1`; a logarithmic interval with right end `hi` on which the moving
graphs satisfy `Small`; and a relative velocity `w` with residual of order `J' ≥ m' - 2`. There is a
threshold for `ε`. Below it let the height be smooth and periodic and, over the sphere and for `0 <
r < hi - 5 / 2`, `s = ε² r`, equal to the graph height with some correction `e`. Then for these `r`
the comparison potential of `w` satisfies `OuterOverlapSide` with `Λ₁` and residual at most `ε ^ A`,
and its words through order `n` on the graphs are at most `ε ^ (-(2 n + 2))`. -/
theorem exists_outerOverlap_layer (B : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hi : ℝ) : ∃ Λ₁ ≥ (0 : ℝ), ∀ A n : ℕ,
    ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀),
      0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential →
      T.outgoing = H.family.outgoing → T.SeedInnerBounds B c → ∀ {m' : ℕ}, A + 1 ≤ m' →
      OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' → ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
      (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
      (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J' : ℕ}, m' ≤ J' + 2 →
      (∃ G, (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good G ∧
        ∀ k, ∀ q ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).dom k,
          hs.coeff.res w k q = H.family.atlas.eps (H.family.atlas.base k.1) ^ J' * G k q) →
      ∀ {η : ℝ} (hη : 0 < η), ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
        ∀ {Hs : Angles × Space → ℝ}, SeedTaperHistory.OuterExactQuietLink T i.1 Hs → ∀ {J : ℝ}, i.1.eps * J = i.1.radius →
        ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
        (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
          outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
            (i.1.eps ^ 2 * r, θ, (y : Space))) →
        ∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere),
          OuterOverlapSide (i.1.eps * J) (i.1.eps ^ 2 * seedTaperEll N Λ aStar) ((i.1.eps)⁻¹ • outerGlobalClock N) Λ₁
            (i.1.eps ^ A) height (H.seedInnerReference hs hw i) (i.1.eps ^ 2 * r, (θ, (y : Space))) ∧
          ∀ v : List MixedLetter, v.length ≤ n → ‖dampingAmbientWord J (H.seedInnerReference hs hw i) v
            (outerExactLift height (i.1.eps ^ 2 * r, (θ, (y : Space))))‖ ≤ (i.1.eps ^ (2 * n + 2))⁻¹ := by
  obtain ⟨Cr, hreact⟩ := SeedTaperTraces.exists_seedInner_reaction.{0, 0} B hc hi
  refine ⟨2 * (2 * |Cr 0| + 3 * |B 2 + 1 + 1|), by positivity, fun A n ↦ ?_⟩
  intro N Λ hN hΛ aStar d₀ r₀ H hℓ T hT hTo hB m' hm' hin M ε₀ hM hhi hε₀ hs w hw J' hJ' hres η hη
  let 𝔸 := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  let d : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ := fun _ _ ↦ 0
  have hd : 𝔸.SeedInnerSmall d := outerOverlap_small_zero 𝔸
  obtain ⟨t, ht₀, ht⟩ := exists_velocity_mem hs hw
  have ht₄ : ∀ k, 𝔸.eps (𝔸.base k) ≤ t → ∀ q ∈ 𝔸.dom k, 1 / 4 ≤ hs.graph.outerChartVel w k q := fun k hk q hq ↦
    (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4).trans (ht k hk q hq).1
  obtain ⟨E, hE, hEe⟩ := hs.exists_seedInner_model hw hin hJ' hres ht₄
  -- The bounds which do not depend on the history.
  obtain ⟨F, hF, hFe⟩ := hreact hB hs w d t hw hd ht₀ ht₄
  obtain ⟨e₁, he₁, hF₁⟩ := hF.2 0
  obtain ⟨e₂, he₂, hsp⟩ := (hs.seedInnerSpeed_controlled hd hB).2 0
  choose e₃ he₃ hrot using fun j : Fin 3 ↦ (hs.seedInner_rot_controlled hd hB (j, j + 1)).2 1
  -- The bounds which may depend on the history.
  obtain ⟨CE, hCE, bE, hbE⟩ := (hE.1 0).exists_abs_le
  obtain ⟨e₄, he₄, hEs⟩ := exists_seedInner_eps_wt_le H.family.atlas M hi ε₀ hM hhi hε₀ CE bE
  obtain ⟨e₅, he₅, hrange⟩ := H.exists_seedInner_range
  obtain ⟨e₆, he₆, hgraph⟩ := H.exists_outerOverlap_reading hTo hs hη
  obtain ⟨e₇, he₇, hword⟩ := H.exists_seedInnerReference_word_le hs hw hℓ n
  let e₀ := min (min (min t e₁) (min e₂ (min (e₃ 0) (min (e₃ 1) (e₃ 2))))) (min (min (min e₄ e₅) (min e₆ e₇))
    (1 / (2 * (|B 1 + 1 + 1 + 1| + 1))))
  have h₃p : 0 < min (e₃ 0) (min (e₃ 1) (e₃ 2)) := lt_min (he₃ 0) (lt_min (he₃ 1) (he₃ 2))
  refine ⟨e₀, by positivity, ?_⟩
  intro i hi' Hs hlink J hJ height e hh hhp heq
  have k₁ := hi'.trans (min_le_left _ _)
  have k₂ := hi'.trans (min_le_right _ _)
  have hit := k₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₁ := k₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hi₂ := k₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₃ (j : Fin 3) : i.1.eps ≤ e₃ j := by
    have h := k₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    fin_cases j
    · exact h.trans (min_le_left _ _)
    · exact h.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact h.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hi₄ := k₂.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hi₅ := k₂.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hi₆ := k₂.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hi₇ := k₂.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hi₉ := k₂.trans (min_le_right _ _)
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hε₁ : i.1.eps ≤ 1 := 𝔸.eps_le_one i
  obtain ⟨hleft, hread⟩ := hgraph i hi₆ hlink hJ hh hhp heq
  have hP := H.seedInner_profile hs hw hT hℓ hd (outerOverlap_clock_eq N) (hrange i.1 hi₅) hread
    (fun r hr ↦ ⟨by linarith only [hr.1, hleft], hr.2⟩) hit (m := m') hEe
  intro r hr θ y
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  obtain ⟨k, hk, hz⟩ := exists_mem_seedInnerDom (A := 𝔸) i hr θ (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero))
  let z : Phys := (r, (θ, (y : Space)))
  let q := 𝔸.seedInnerChart k z
  have hq : q ∈ 𝔸.dom k := seedInnerChart_mem (fun r hr ↦ by
    rw [𝔸.lo_eq, hk]
    exact ⟨by linarith only [(hread.subset hr).1], by
      change r < hi
      linarith only [(hread.subset hr).2, (show 𝔸.hi = hi from rfl)]⟩) hz
  have hkε : 𝔸.eps (𝔸.base k) = i.1.eps := by rw [hk]; rfl
  have hR : hs.graph.outerChartVel w k q ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
    ht k (by change 𝔸.eps (𝔸.base k) ≤ t; rw [hkε]; exact hit) q hq
  have hv := hP.velocity k hk z hz hy
  have hv₂ := hP.slope k hk z hz hy
  have hv₃ := hP.residual k hk z hz hy
  rw [outerOverlap_shift_zero] at hv hv₂
  refine ⟨⟨?_, ?_, ?_⟩, fun v hv ↦ ?_⟩
  · have h₁ : outerExactModelRate (i.1.eps * J) height (H.seedInnerReference hs hw i)
        (i.1.eps ^ 2 * r, (θ, (y : Space))) = hs.graph.outerChartVel w k q := hv
    rw [h₁]
    exact ⟨by linarith only [hR.1], by linarith only [hR.2]⟩
  · have h₁ : 2 * dampingAmbientWord (i.1.eps * J) (H.seedInnerReference hs hw i) [none, none]
        (outerExactLift height (i.1.eps ^ 2 * r, (θ, (y : Space)))) = hs.seedInnerSlope w k q := hv₂
    rw [h₁]
    have h₂ := hFe k (by rw [hkε]; exact hit) hq
    have h₃ : |F k q| ≤ |Cr 0| := by
      have h₄ := hF₁ k (by rw [hkε]; exact hi₁) q hq (mem_univ _) [] le_rfl
      have h₅ : (1 : ℝ) * |F k q| ≤ Cr 0 := h₄
      rw [one_mul] at h₅
      exact h₅.trans (le_abs_self _)
    rw [← h₂] at h₃
    unfold seedInnerReaction at h₃
    rw [outerOverlap_shift_zero, outerOverlap_shift_zero] at h₃
    refine slope_le ?_ hR h₃ ?_
    · have h₄ := hsp k (by rw [hkε]; exact hi₂) q hq (mem_univ _) [] le_rfl
      have h₅ : (1 : ℝ) * |hs.seedInnerSpeed d k q| ≤ B 1 + 1 + 1 + 1 := h₄
      rw [one_mul] at h₅
      rw [abs_mul, abs_of_pos (𝔸.eps_pos _), hkε]
      have h₆ := (le_div_iff₀ (by positivity)).mp hi₉
      have h₇ := mul_le_mul_of_nonneg_left (h₅.trans (le_abs_self _)) hε.le
      linarith only [h₆, h₇, hε]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ |B 2 + 1 + 1|) fun j _ ↦ ?_).trans_eq ?_)
      · have h₄ := hrot j k (by rw [hkε]; exact hi₃ j) q hq (mem_univ _) [some (.inr j)] le_rfl
        have h₅ : (1 * 1 : ℝ) * |𝔸.rot (j, j + 1) (𝔸.rot (j, j + 1) (𝔸.seedInnerShift d (T.rise ε₀))) k q| ≤ B 2 + 1 + 1 := h₄
        rw [one_mul, one_mul] at h₅
        exact h₅.trans (le_abs_self _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  · have h₁ : outerExactModel (i.1.eps * J) (i.1.eps ^ 2 * seedTaperEll N Λ aStar) ((i.1.eps)⁻¹ • outerGlobalClock N)
        (H.seedInnerReference hs hw i) (outerExactLift height (i.1.eps ^ 2 * r, (θ, (y : Space)))) =
          𝔸.eps (𝔸.base k) ^ m' * 𝔸.seedInnerShift d E k q := hv₃
    rw [h₁, outerOverlap_shift_zero, hkε, abs_mul, abs_of_pos (pow_pos hε _)]
    have h₂ := hEs i hi₄ q.1.1 (by rw [← hk, ← 𝔸.lo_eq]; exact hq.1.1.1) hq.1.1.2
    have h₃ : i.1.eps * |E k q| ≤ 1 := (mul_le_mul_of_nonneg_left (hbE k q hq) hε.le).trans h₂
    calc i.1.eps ^ m' * |E k q| ≤ i.1.eps ^ (A + 1) * |E k q| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε₁ hm') (abs_nonneg _)
      _ = i.1.eps ^ A * (i.1.eps * |E k q|) := by ring
      _ ≤ i.1.eps ^ A * 1 := mul_le_mul_of_nonneg_left h₃ (pow_nonneg hε.le _)
      _ = _ := mul_one _
  · obtain ⟨Q, hQ', hQ, -, hch⟩ := H.seedInner_graph_point hs hd hread hk hz hy
    exact hword i hi₇ J hJ k hk Q hQ (outerExactLift height (i.1.eps ^ 2 * r, (θ, (y : Space)))) ⟨mem_univ _, hz.2⟩ hy
      hch v hv

end NLW
