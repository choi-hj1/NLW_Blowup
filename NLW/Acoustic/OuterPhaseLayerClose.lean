module

public import NLW.Acoustic.OuterPhaseLayerAt
public import NLW.Acoustic.OuterPhasePrimitiveTransition
import NLW.Acoustic.OuterPhaseExpandSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition of (2.11) for the actual layer

Theorem 2, (2.11) (Section 6.4). A profile which is close to the comparison potential of the
transition has, on the logarithmic interval, the descriptions by the inward waves for `κ ≥ 1 - ε²`
and by the outgoing waves for `κ ≤ 1`. The layer satisfies the hypotheses of the transition
theorems. The closeness of the profile is a hypothesis.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

/-- **The transition of (2.11) for the actual layer.** Let the history have `N ≥ 56033280`, `ℓ > 0`
and traces `T` with the bounds `BB` and `c > 0`, with the smallness `hs` on the logarithmic interval
and `w` in the algebra. Let `a₀ ≥ 0` and `0 < τ ≤ 1`. For all small `ε`, depending on all of these,
and for `κ` in the range `-(hi - 2 - X) ≤ (κ - 1) / ε² ≤ M log (1 / ε) - 1 - X`, `X = 2 |BB 0| + 1`:
let `Gc` be a profile which is twice differentiable on the orbit of the clock at the point, and
whose difference to the comparison potential `seedInnerReference` has the description without waves
with an error at most `τ / 2` and a derivative in `κ` at most `a₀ ε`. Then `Gc` has the description
`OuterPhaseInwardCloseAt` if `κ ≥ 1 - ε²`, and `OuterPhaseOutgoingCloseAt` if `κ ≤ 1`, with `τ` and
with `a = 8 c' + 12 A c₁² + 2 a₀ + 20`, where `c' = 491520³`, `A = outerPhaseLayerConst BB c hi` and
`c₁ = outerPhaseLayerMapConst N Λ`. The number `a` depends on the history through `BB`, `c` only. -/
theorem exists_outerPhaseCloseAt_of_layer (hN' : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) {BB : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hT : T.SeedInnerBounds BB c) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ ε₁ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ ε₀), u.eps ≤ ε₁ → ∀ (Gc : Seed → ℝ) (θ : Angles)
      (κ : ℝ) (n : UnitSphere), -(hi - 2 - (2 * |BB 0| + 1)) ≤ (u.eps ^ 2)⁻¹ * (κ - 1) →
      (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log u.eps⁻¹ - 1 - (2 * |BB 0| + 1) →
      ContDiffAt ℝ 2 (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space)) →
      let E := fun q : Profile ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc q -
        rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed (H.seedInnerReference hs hw ⟨u, hu⟩)) q
      let a := 8 * outerPhaseExpandConst + 12 * outerPhaseLayerConst BB c hi * outerPhaseLayerMapConst N Λ ^ 2 +
        2 * a₀ + 20
      ∀ (η : ℝ) (v : ℕ → OuterPhaseWave), 0 ≤ η → η ≤ τ / 2 → OuterPhaseLeading u.radius u.eps η 0 0 ∅ v E κ n →
      |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a₀ * u.eps →
      (1 - u.eps ^ 2 ≤ κ → H.OuterPhaseInwardCloseAt u a τ Gc θ κ n) ∧
        (κ ≤ 1 → H.OuterPhaseOutgoingCloseAt u a τ Gc θ κ n) := by
  have hA := outerPhaseLayerConst_nonneg BB c hi
  have hc₁ := one_le_outerPhaseLayerMapConst N Λ
  obtain ⟨e₁, he₁, h₁⟩ := H.exists_outerPhaseLayer_reference hs hw hc hT (show 0 < τ / 8 by positivity)
    (by linarith only [hτ₁])
  obtain ⟨e₂, he₂, h₂⟩ := H.exists_outerPhaseInwardCloseAt_transition hA hc₁ ha₀ hτ hτ₁
  obtain ⟨e₃, he₃, h₃⟩ := H.exists_outerPhaseOutgoingCloseAt_transition hN' hℓ hA hc₁ ha₀ hτ hτ₁
  refine ⟨min e₁ (min (e₂ / 2) (e₃ / 2)), by positivity, ?_⟩
  intro u hu hue Gc θ κ n hκ₁ hκ₂ hGc E a η v hη hητ hE hE₁
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hu₂ : u.eps < e₂ := by
    linarith only [hue.trans ((min_le_right _ _).trans (min_le_left _ _)), show (0 : ℝ) < e₂ from he₂]
  have hu₃ : u.eps < e₃ := by
    linarith only [hue.trans ((min_le_right _ _).trans (min_le_right _ _)), show (0 : ℝ) < e₃ from he₃]
  obtain ⟨⟨hκ, hκ'⟩, h, m, b₀, e, Γ, u₀, k₁, k₂, ⟨k₃, k₄, -⟩, k₆, k₇⟩ :=
    h₁ u hu (hue.trans (min_le_left _ _)) θ κ n hκ₁ hκ₂
  obtain ⟨hκl, hκu⟩ := abs_le.mp hκ'
  have hΓ : 0 < Γ := hc.trans_le k₃
  have hlog : 0 < u₀ / (Γ + u₀) ∧ u₀ / (Γ + u₀) < 1 := by
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith only [hΓ]
  obtain ⟨b₁, b₂⟩ := abs_le.mp k₆
  set rate := u.eps⁻¹ • seedTaperRates N with hrate
  set ref := rayGeomSlice rate θ (outerPhaseExpandSeed (H.seedInnerReference hs hw ⟨u, hu⟩)) with href
  -- The smoothness of the three parts of the reference.
  have hclock : ContDiff ℝ ∞ fun q : Profile ↦
      ((q.2.1, ((2 * Real.pi)⁻¹ • (q.1 • rate + θ), q.2.2)) : AcousticPhysicalSectionPoint) := by fun_prop
  have hrefs : ContDiffAt ℝ 2 ref (0, κ, (n : Space)) :=
    (((H.contDiff_seedInnerReference hs hw hℓ ⟨u, hu⟩).comp hclock).contDiffAt).of_le (by simp)
  have htap : ContDiffAt ℝ 2 (rayGeomSlice rate θ (H.tapered u)) (0, κ, (n : Space)) := by
    have hnear : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), (1 + u.start) / 2 < q.2.1 :=
      (continuous_snd.fst.continuousAt (x := ((0, κ, (n : Space)) : Profile))).eventually (lt_mem_nhds hκ)
    have h₄ : ContDiffAt ℝ 2 (fun q : Profile ↦ H.seedInnerInward u
        (q.2.1, ((2 * Real.pi)⁻¹ • (q.1 • rate + θ), q.2.2))) (0, κ, (n : Space)) :=
      (((H.contDiff_seedInnerInward hℓ u).comp hclock).contDiffAt).of_le (by simp)
    exact h₄.congr_of_eventuallyEq (hnear.mono fun q hq ↦ (H.rayGeomSlice_seedInnerInward u θ hq.le).symm)
  have hlay : ContDiffAt ℝ 2 (outerPhaseExpandLayer u.eps h m b₀ e) (0, κ, (n : Space)) :=
    (outerPhaseLeading_layer v (H.packet u).radius_ge_one he he₁ hc₁ k₁ k₂).regular
  -- The difference of the reference to the inward potential and the layer vanishes at the unit directions.
  let D : Profile → ℝ := fun q ↦ ref q - (rayGeomSlice rate θ (H.tapered u) q + outerPhaseExpandLayer u.eps h m b₀ e q)
  have hD := outerPhaseLeading_of_sphere_zero (J := u.radius) (ε := u.eps) v (D := D) (hrefs.sub (htap.add hlay))
    (k₇.mono fun q hq hq₁ ↦ sub_eq_zero.mpr (hq hq₁))
  let E' : Profile → ℝ := fun q ↦ E q + D q
  have hE' : OuterPhaseLeading u.radius u.eps η 0 0 ∅ v E' κ n := by
    have h₄ := hE.add hD
    rwa [add_zero, add_zero] at h₄
  have hE'₁ : |fderiv ℝ E' (0, κ, (n : Space)) (0, 1, 0)| ≤ a₀ * u.eps := by
    have h₄ := hD.radial_first
    rw [sub_zero] at h₄
    have h₅ := abs_eq_zero.mp (le_antisymm h₄ (abs_nonneg _))
    rw [fderiv_fun_add (hE.regular.differentiableAt (by simp)) (hD.regular.differentiableAt (by simp)), add_apply, h₅,
      add_zero]
    exact hE₁
  have hG : rayGeomSlice rate θ Gc =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ rayGeomSlice rate θ (H.tapered u) q +
      (outerPhaseExpandLayer u.eps h m b₀ e q + E' q) := Eventually.of_forall fun q ↦ by
    change rayGeomSlice rate θ Gc q = _ + (_ + ((rayGeomSlice rate θ Gc q - ref q) + (ref q - (_ + _))))
    ring
  have hb : -(τ / 8) ≤ fderiv ℝ (fderiv ℝ h) ((u.eps ^ 2)⁻¹ * κ + b₀, m (0, κ, (n : Space)) + e) (1, 0) (1, 0) := by
    linarith only [b₁, hlog.1, hτ]
  have hb' : 2 * fderiv ℝ (fderiv ℝ h) ((u.eps ^ 2)⁻¹ * κ + b₀, m (0, κ, (n : Space)) + e) (1, 0) (1, 0) ≤
      1 + τ / 8 := by
    linarith only [b₂, hlog.2]
  constructor
  · intro h₄
    exact h₂ u hu₂ Gc θ κ ⟨h₄, by linarith only [hκu]⟩ n h m b₀ e E' η v k₁ k₂ hb hb' hη hητ hE' hE'₁ hG
  · intro h₄
    exact h₃ u hu₃ Gc θ κ ⟨by linarith only [hκl], h₄⟩ n h m b₀ e E' η v k₁ k₂ hb hb' hη hητ hE' hE'₁ hG

end SeedTaperHistory

end NLW
