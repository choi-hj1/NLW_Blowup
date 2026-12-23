module

public import NLW.Acoustic.OuterPhaseLayerMain
public import NLW.Acoustic.OuterPhaseExpandJoin
import all NLW.Acoustic.SeedInnerInward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison potential of the transition as a layer reference

Theorem 2 (Section 6.4) and Proposition 4.3. For an actual inward history the comparison potential
of the transition satisfies `OuterPhaseExpandLayerAt` on the logarithmic interval. The constants are
given by the bounds of the traces at `κ = 1`, by the right end of the interval and by `N`, `Λ`. Only
the bound on `ε` depends on the history. Above the interval the tapered inward potential itself is
such a reference.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The constant of the linear map of the layer variables: the rates of the two time angles and the shear of
the charts. -/
@[expose] def outerPhaseLayerMapConst (N Λ : ℕ) : ℝ := 1 + ‖seedTaperRates N‖ + |(Λ : ℝ) / (10 * (N : ℝ))|

theorem one_le_outerPhaseLayerMapConst (N Λ : ℕ) : 1 ≤ outerPhaseLayerMapConst N Λ := by
  have h₁ := norm_nonneg (seedTaperRates N)
  have h₂ := abs_nonneg ((Λ : ℝ) / (10 * (N : ℝ)))
  unfold outerPhaseLayerMapConst
  linarith only [h₁, h₂]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)

/-- The tapered inward potential is a reference with the layer zero, for `start < κ`, `A, c₁, Υ ≥ 0` and
`Γ₀ > 0`. -/
theorem outerPhaseExpandLayerAt_tapered (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] {A c₁ Γ₀ Υ : ℝ}
    (hA : 0 ≤ A) (hc₁ : 0 ≤ c₁) (hΓ₀ : 0 < Γ₀) (hΥ : 0 ≤ Υ) {u : H.Index} (θ : Angles) {κ : ℝ} (hκ : u.start < κ)
    (n : UnitSphere) : H.OuterPhaseExpandLayerAt W A c₁ Γ₀ Υ u (H.outerPhaseExpandTapered u) θ κ n := by
  have he := u.eps_pos
  have h₁ : fderiv ℝ (fun _ : ℝ × W ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun q ↦ fderiv_const_apply 0
  have hb (z : ℝ × W) : fderiv ℝ (fderiv ℝ fun _ : ℝ × W ↦ (0 : ℝ)) z (1, 0) (1, 0) = 0 := by
    rw [h₁, fderiv_fun_const]
    rfl
  refine ⟨hκ, fun _ ↦ 0, 0, 0, 0, (OuterPhaseExpandTwo.const _ _).mono hA, fun t s v ↦ ?_, ?_, ?_, fun _ ↦ ?_⟩
  · rw [zero_apply, norm_zero]
    positivity
  · rw [hb, abs_zero]
    exact zero_le_one
  · refine Eventually.of_forall fun q _ ↦ ?_
    rw [rayGeomSlice_outerPhaseExpandTapered, outerPhaseExpandLayer, mul_zero, add_zero]
  · refine ⟨Γ₀, 0, le_rfl, le_rfl, hΥ, ?_⟩
    rw [hb, mul_zero]
    positivity

/-- The inward potential on the section is the tapered one for `κ ≥ (1 + start) / 2`. -/
theorem rayGeomSlice_seedInnerInward (u : H.Index) (θ : Angles) {q : Profile} (hq : (1 + u.start) / 2 ≤ q.2.1) :
    H.seedInnerInward u (q.2.1, ((2 * Real.pi)⁻¹ • (q.1 • (u.eps⁻¹ • seedTaperRates N) + θ), q.2.2)) =
      rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q := by
  change H.seedInnerStep u q.2.1 * H.slabPotential u (q.2.1, u.radius • q.2.2,
    (2 * Real.pi) • ((2 * Real.pi)⁻¹ • (q.1 • (u.eps⁻¹ • seedTaperRates N) + θ))) = _
  rw [H.step_eq_one hq, one_mul, smul_inv_smul₀ (by positivity)]
  rfl

variable {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

/-- The comparison potential of the transition through the layer function. For a history with traces `T`
which have the bounds `BB` and `c > 0`, the smallness `hs` on the logarithmic interval, `w` in the algebra
and `0 < τ ≤ 1`: for all small `ε`, for all angles, all points of the sphere and all `κ` with
`-(hi - 2 - X) ≤ (κ - 1) / ε² ≤ M log (1 / ε) - 1 - X`, `X = 2 |BB 0| + 1`, one has `(1 + start) / 2 < κ`
and `|κ - 1| ≤ ε`, and on the orbit of the clock and at the unit directions near the point
`seedInnerReference` is the tapered inward potential plus `ε⁴ h(ε⁻² κ + b₀, m q + e)`. The bounds of `h` and
`m` are those of `Small.exists_outerPhaseLayer`. -/
theorem exists_outerPhaseLayer_reference {BB : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hT : T.SeedInnerBounds BB c) {τ : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ ε₁ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ ε₀), u.eps ≤ ε₁ →
      ∀ (θ : Angles) (κ : ℝ) (n : UnitSphere),
      -(hi - 2 - (2 * |BB 0| + 1)) ≤ (u.eps ^ 2)⁻¹ * (κ - 1) →
      (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log u.eps⁻¹ - 1 - (2 * |BB 0| + 1) →
      ((1 + u.start) / 2 < κ ∧ |κ - 1| ≤ u.eps) ∧
      ∃ (h : ℝ × Tan → ℝ) (m : Profile →L[ℝ] Tan) (b₀ : ℝ) (e : Tan) (Γ u₀ : ℝ),
        let z : ℝ × Tan := ((u.eps ^ 2)⁻¹ * κ + b₀, m (0, κ, (n : Space)) + e)
        OuterPhaseExpandTwo (outerPhaseLayerConst BB c hi) h z ∧
        (∀ (t r : ℝ) (v : Space), ‖m (t, r, u.radius⁻¹ • v)‖ ≤
          outerPhaseLayerMapConst N Λ * u.eps⁻¹ * (|t| + |r| + ‖v‖)) ∧
        (c ≤ Γ ∧ 0 < u₀ ∧ u₀ ≤ Real.exp (|hi| / c)) ∧
        |2 * fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0) - u₀ / (Γ + u₀)| ≤ τ ∧
        ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed (H.seedInnerReference hs hw ⟨u, hu⟩)) q =
            rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + outerPhaseExpandLayer u.eps h m b₀ e q := by
  obtain ⟨e₁, he₁, h₁⟩ := hs.exists_outerPhaseLayer hw hc hT (seedTaperRates N) hτ hτ₁
  obtain ⟨e₂, he₂, h₂⟩ := H.exists_seedInner_range
  obtain ⟨e₃, he₃, -, h₃⟩ := exists_seedTaper_eps_mul_log_le M 0
  refine ⟨min (min e₁ e₂) (min e₃ hi⁻¹), lt_min (lt_min he₁ he₂) (lt_min he₃ (inv_pos.mpr hhi)), ?_⟩
  intro u hu hue θ κ n hκ₁ hκ₂
  have he := u.eps_pos
  obtain ⟨h, m, b₀, e, Γ, u₀, k₁, k₂, k₃, k₆, k₇⟩ :=
    h₁ ⟨u, hu⟩ (hue.trans ((min_le_left _ _).trans (min_le_left _ _))) θ κ n hκ₁ hκ₂
  -- The height is close to one.
  have hrange := (h₂ u (hue.trans ((min_le_left _ _).trans (min_le_right _ _)))).1
  have hX := abs_nonneg (BB 0)
  have hε₂ : (0 : ℝ) < u.eps ^ 2 := pow_pos he 2
  have hκl : -u.eps ≤ κ - 1 := by
    have a₁ : u.eps * hi ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hue.trans ((min_le_right _ _).trans (min_le_right _ _))) hhi.le
      rwa [inv_mul_cancel₀ hhi.ne'] at this
    have a₂ : -hi ≤ (u.eps ^ 2)⁻¹ * (κ - 1) := by
      refine le_trans ?_ hκ₁
      linarith only [hX]
    have a₃ := mul_le_mul_of_nonneg_left a₂ hε₂.le
    rw [mul_inv_cancel_left₀ hε₂.ne'] at a₃
    have a₄ := mul_le_mul_of_nonneg_left a₁ he.le
    linarith only [a₃, a₄]
  have hκu : κ - 1 ≤ u.eps := by
    have a₁ := h₃ u.eps he (hue.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have a₂ : (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log u.eps⁻¹ + 0 := by
      refine hκ₂.trans ?_
      linarith only [hX]
    have a₃ := mul_le_mul_of_nonneg_left a₂ hε₂.le
    rw [mul_inv_cancel_left₀ hε₂.ne'] at a₃
    have a₄ := mul_le_mul_of_nonneg_left a₁ he.le
    linarith only [a₃, a₄, he]
  have hκ : (1 + u.start) / 2 < κ := by linarith only [hrange, hκl]
  refine ⟨⟨hκ, abs_le.mpr ⟨hκl, hκu⟩⟩, h, m, b₀, e, Γ, u₀, k₁, k₂, k₃, k₆, ?_⟩
  have hnear : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), (1 + u.start) / 2 < q.2.1 :=
    (continuous_snd.fst.continuousAt (x := ((0, κ, (n : Space)) : Profile))).eventually (lt_mem_nhds hκ)
  filter_upwards [k₇, hnear] with q a₁ a₂ hq
  refine Eq.trans ?_ (congrArg₂ (· + ·) (H.rayGeomSlice_seedInnerInward u θ a₂.le) (a₁ hq))
  rfl

/-- **The layer of the actual histories.** Fix the bounds `BB` and `c > 0` of the traces at `κ = 1`
(`SeedInnerBounds`) and the right end `hi` of the logarithmic interval. For a history with traces `T` which
have these bounds, the smallness `hs` on the interval from `-M log (1 / ε) - 1` to `hi`, and `w` in the
algebra: for all small `ε`, depending on all of these, for all angles, all points of the sphere and all `κ`
with `-(hi - 2 - X) ≤ (κ - 1) / ε² ≤ M log (1 / ε) - 1 - X`, `X = 2 |BB 0| + 1`, the comparison potential
`seedInnerReference` satisfies `OuterPhaseExpandLayerAt` with `A = outerPhaseLayerConst BB c hi`, with
`c₁ = outerPhaseLayerMapConst N Λ`, `Γ₀ = c` and `Υ = exp (|hi| / c)`. In particular twice the second
derivative of the layer function in the first variable is at most `u₀ / (Γ + u₀) + Γ₀ / (16 (Γ₀ + Υ))`, at
all points of the sphere. -/
theorem exists_outerPhaseExpandLayerAt {BB : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hT : T.SeedInnerBounds BB c) :
    ∃ ε₁ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ ε₀), u.eps ≤ ε₁ →
      ∀ (θ : Angles) (κ : ℝ) (n : UnitSphere),
      -(hi - 2 - (2 * |BB 0| + 1)) ≤ (u.eps ^ 2)⁻¹ * (κ - 1) →
      (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log u.eps⁻¹ - 1 - (2 * |BB 0| + 1) →
      H.OuterPhaseExpandLayerAt Tan (outerPhaseLayerConst BB c hi) (outerPhaseLayerMapConst N Λ) c
        (Real.exp (|hi| / c)) u (H.seedInnerReference hs hw ⟨u, hu⟩) θ κ n := by
  set Υ := Real.exp (|hi| / c) with hΥ
  have hΥ₀ : 0 < Υ := Real.exp_pos _
  set τ := min 1 (c / (c + Υ) / 16) with hτ
  have hτ₀ : 0 < τ := lt_min one_pos (by positivity)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτ₂ : τ ≤ c / (c + Υ) / 16 := min_le_right _ _
  obtain ⟨e₁, he₁, h₁⟩ := H.exists_outerPhaseLayer_reference hs hw hc hT hτ₀ hτ₁
  refine ⟨e₁, he₁, ?_⟩
  intro u hu hue θ κ n hκ₁ hκ₂
  obtain ⟨⟨hκ, -⟩, h, m, b₀, e, Γ, u₀, k₁, k₂, ⟨k₃, k₄, k₅⟩, k₆, k₇⟩ := h₁ u hu hue θ κ n hκ₁ hκ₂
  have hΓ : 0 < Γ := hc.trans_le k₃
  have hlog : 0 < u₀ / (Γ + u₀) ∧ u₀ / (Γ + u₀) < 1 := by
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith only [hΓ]
  obtain ⟨b₁, b₂⟩ := abs_le.mp k₆
  refine ⟨by linarith only [hκ, (H.start_mem u).2], h, m, b₀, e, k₁, k₂, ?_, k₇,
    fun _ ↦ ⟨Γ, u₀, k₃, k₄.le, k₅, ?_⟩⟩
  · rw [abs_le]
    constructor <;> linarith only [b₁, b₂, hlog.1, hlog.2, hτ₁]
  · linarith only [b₂, hτ₂]

end SeedTaperHistory

end NLW
