module

public import NLW.Acoustic.OuterPhaseLayerTrace
public import NLW.Acoustic.OuterPhaseLayerFast
import NLW.Acoustic.SeedTaperStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the layer potential

Section 4.2, (4.11), Proposition 4.3 and Theorem 2 (Section 6.4). The layer potential is `ε⁴ h`,
where `h` is a function of `(κ - 1) / ε²`, of the chart position over `ε` and of the angles. On the
graphs over the whole logarithmic interval its first two derivatives are bounded by a constant which
depends on the bounds of the traces and on the right end of the interval, and twice its second
derivative in the first variable is within `τ` of `u₀ / (Γ + u₀)`, where `u₀` is the function `R̂₀`
of (4.11). The bound on `ε` may depend on everything.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)

/-- The constant of the second order bounds of the layer function: `BB` bounds the traces at `κ = 1`, `c` is
the lower bound of `Γ` and `hi` the right end of the logarithmic interval. -/
@[expose] def outerPhaseLayerConst (BB : ℕ → ℝ) (c hi : ℝ) : ℝ :=
  4 + 4 * (|BB 1| + 1) + (|BB 1| + 1) ^ 2 + Real.exp (|hi| / c) * (1 + (|BB 1| + 1) + (|BB 2| + 1))

theorem outerPhaseLayerConst_nonneg (BB : ℕ → ℝ) (c hi : ℝ) : 0 ≤ outerPhaseLayerConst BB c hi := by
  unfold outerPhaseLayerConst
  positivity

variable {ι K : Type*}

/-- Two families which agree up to `ε` times a third one: the tangential derivatives of the sum over the
logarithmic interval, if the first family does not depend on the angles. -/
private theorem exists_tangent {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
    {X X₀ X₁ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (h₀ : (S.layer M hi ε₀ hM hhi hε₀).Good X₀)
    (hslow : SeedTaperSlow (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow X₀)
    (h₁ : (S.layer M hi ε₀ hM hhi hε₀).Good X₁)
    (he : ∀ k, EqOn (X k) (fun q ↦ X₀ k q + S.eps (S.base k.1) * X₁ k q) ((S.layer M hi ε₀ hM hhi hε₀).dom k)) :
    ∃ ε₁ > (0 : ℝ), ∀ k, S.eps (S.base k.1) ≤ ε₁ → ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k,
      (∀ v, |fderiv ℝ (X k) q (outerPhaseLayerDir (S.eps (S.base k.1)) v)| ≤ ‖v‖) ∧
        ∀ v v', |fderiv ℝ (fderiv ℝ (X k)) q (outerPhaseLayerDir (S.eps (S.base k.1)) v)
          (outerPhaseLayerDir (S.eps (S.base k.1)) v')| ≤ ‖v‖ * ‖v'‖ := by
  obtain ⟨e₁, he₁, k₁⟩ := exists_outerPhaseLayer_small h₀ (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨e₂, he₂, k₂⟩ := exists_outerPhaseLayer_small h₁ (by norm_num : (0 : ℝ) < 1 / 6)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun k hk q hq ↦ ?_⟩
  have heq : X k =ᶠ[𝓝 q] fun q ↦ X₀ k q + S.eps (S.base k.1) * X₁ k q := by
    filter_upwards [((S.layer M hi ε₀ hM hhi hε₀).isOpen_dom k).mem_nhds hq] with p hp
    exact he k hp
  obtain ⟨f₁, f₂⟩ := outerPhaseLayer_fast_zero hslow h₀.reg hq
  obtain ⟨r₁, r₂⟩ := outerPhaseLayer_tangent (a₁ := 0) (a₂ := 0) (S.eps_pos (S.base k.1)) (S.eps_le_one _)
    ((h₀.reg.contDiffAt hq).of_le (by simp)) (k₁ k (hk.trans (min_le_left _ _)) q hq).2
      (k₂ k (hk.trans (min_le_right _ _)) q hq).2 (fun v ↦ by rw [f₁, abs_zero, zero_mul])
        (fun v v' ↦ by rw [f₂, abs_zero, zero_mul]) le_rfl le_rfl
  refine ⟨fun v ↦ ?_, fun v v' ↦ ?_⟩
  · rw [heq.fderiv_eq]
    refine (r₁ v).trans ?_
    linarith only [norm_nonneg v]
  · rw [heq.fderiv.fderiv_eq]
    refine (r₂ v v').trans ?_
    linarith only [mul_nonneg (norm_nonneg v) (norm_nonneg v')]

namespace SeedTaperTraces

variable {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- The traces of the layer function and of its slope in the directions of the scaled position and of the
angles. -/
private theorem Small.exists_trace_tangent (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hw : (𝔸).Good w) :
    ∃ ε₁ > (0 : ℝ), ∀ k : 𝕂, S.eps (S.base k.1) ≤ ε₁ → ∀ q ∈ (𝔸).dom k,
      ((∀ v, |fderiv ℝ (hs.graph.outerPhaseLayerValue w k) q (outerPhaseLayerDir (S.eps (S.base k.1)) v)| ≤ ‖v‖) ∧
        ∀ v v', |fderiv ℝ (fderiv ℝ (hs.graph.outerPhaseLayerValue w k)) q
          (outerPhaseLayerDir (S.eps (S.base k.1)) v) (outerPhaseLayerDir (S.eps (S.base k.1)) v')| ≤ ‖v‖ * ‖v'‖) ∧
      ∀ v, |fderiv ℝ (hs.graph.outerPhaseLayerSlope w k) q (outerPhaseLayerDir (S.eps (S.base k.1)) v)| ≤ ‖v‖ := by
  let C := hs.coeff
  let G : 𝕂 → Lift → ℝ := fun k q ↦ 1 / 2 * (C.speed k q + w k q + (𝔸).eps ((𝔸).base k) * (C.speed k q * w k q))
  have hc := SeedTaperAtlas.Good.const (𝔸)
  have hG : (𝔸).Good G := (hc (1 / 2)).mul ((C.speed_good.add hw).add
    ((SeedTaperAtlas.Good.eps (𝔸)).mul (C.speed_good.mul hw)))
  have hhalf : (𝔸).Good (fun _ _ ↦ (1 / 2 : ℝ)) := hc (1 / 2)
  -- The value.
  have hslow₀ : SeedTaperSlow (𝔸).toSeedTaperWindow (fun _ _ ↦ (1 / 2 : ℝ)) := fun _ _ _ _ _ ↦ rfl
  obtain ⟨e₁, he₁, h₁⟩ := exists_tangent (X := hs.graph.outerPhaseLayerValue w)
    (C.root_good.mul (C.tail_good hhalf))
    (C.gap_prop.slow_root.comp₂ (hslow₀.tail C.gap_prop) fun a b ↦ a * b)
    (C.root_good.mul (C.tail_good hG)) (fun k q hq ↦ by
      have h₂ : C.pot w k q = seedTaperTail (𝔸).toSeedTaperWindow C.gap (fun _ _ ↦ (1 / 2 : ℝ)) k q +
          (𝔸).eps ((𝔸).base k) ^ 1 * seedTaperTail (𝔸).toSeedTaperWindow C.gap G k q := by
        refine Eq.trans ?_ (SeedTaperCoeff.tail_add_mul (C := C) hhalf hG 1 k hq)
        refine SeedTaperCoeff.tail_congr (C := C) (fun k q _ ↦ ?_) k hq
        change 1 / 2 * (1 + (𝔸).eps ((𝔸).base k) * C.speed k q) * (1 + (𝔸).eps ((𝔸).base k) * w k q) =
          1 / 2 + (𝔸).eps ((𝔸).base k) ^ 1 * (1 / 2 * (C.speed k q + w k q +
            (𝔸).eps ((𝔸).base k) * (C.speed k q * w k q)))
        ring
      change C.root k q * C.pot w k q = _
      rw [h₂, pow_one]
      change _ = C.root k q * _ + (𝔸).eps ((𝔸).base k) * (C.root k q * _)
      ring)
  -- The slope.
  obtain ⟨e₂, he₂, h₂⟩ := exists_tangent (X := hs.graph.outerPhaseLayerSlope w)
    ((hc (-(1 / 2))).mul C.root_good)
    (C.gap_prop.slow_root.comp₂ C.gap_prop.slow_root fun a _ ↦ -(1 / 2) * a)
    ((hc (-(1 / 2))).mul (C.root_good.mul hw)) (fun k q _ ↦ by
      change -(1 / 2) * (C.root k q * (1 + (𝔸).eps ((𝔸).base k) * w k q)) =
        -(1 / 2) * C.root k q + (𝔸).eps ((𝔸).base k) * (-(1 / 2) * (C.root k q * w k q))
      ring)
  exact ⟨min e₁ e₂, lt_min he₁ he₂, fun k hk q hq ↦ ⟨h₁ k (hk.trans (min_le_left _ _)) q hq,
    (h₂ k (hk.trans (min_le_right _ _)) q hq).1⟩⟩

/-- **The bounds of the layer function.** Let `T` be traces at `κ = 1` with the bounds `BB` and `c > 0` of
`SeedInnerBounds`, with the smallness `hs` on the logarithmic interval from `-M log (1 / ε) - 1` to `hi`,
and let the layer have the velocity `u₀ (1 + ε w)` with `w` in the algebra. For `0 < τ ≤ 1` and all small
`ε`, at every point `q` of the interval and of a chart: the function `h` of the layer, read at the point `x`
of the graph over `q`, has first two derivatives at most `outerPhaseLayerConst BB c hi`, and twice its
second derivative in the first variable is within `τ` of `u₀ / (Γ + u₀)`. Here `Γ ≥ c` and
`0 < u₀ ≤ exp (|hi| / c)`. The bound on `ε` may depend on `T`, `M`, `hi`, `w` and `τ`. -/
theorem Small.exists_outerPhaseLayer_two (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hw : (𝔸).Good w) {BB : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : T.SeedInnerBounds BB c) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ ε₁ > (0 : ℝ), ∀ k : 𝕂, S.eps (S.base k.1) ≤ ε₁ → ∀ q ∈ (𝔸).dom k, ∀ x : ℝ × Tan,
      outerPhaseLayerPoint (S.eps (S.base k.1)) x = seedTaperGraphMap (T.rise ε₀ k) q →
      let h := hs.graph.outerPhaseLayerFun w k
      let Γ := hs.coeff.gap k q
      let u₀ := hs.coeff.root k q
      OuterPhaseExpandTwo (outerPhaseLayerConst BB c hi) h x ∧ (c ≤ Γ ∧ 0 < u₀ ∧ u₀ ≤ Real.exp (|hi| / c)) ∧
        |2 * fderiv ℝ (fderiv ℝ h) x (1, 0) (1, 0) - u₀ / (Γ + u₀)| ≤ τ := by
  let C := hs.coeff
  have hd : ∀ k, ∀ q ∈ (𝔸).dom k, 1 / 2 ≤ 1 + (𝔸).eps ((𝔸).base k) * C.speed k q := hs.speed_le
  let G : 𝕂 → Lift → ℝ := fun k q ↦ C.root k q * (C.rate k q * (w k q - C.speed k q) +
    seedTaperDir seedTaperNull w k q)
  have hG : (𝔸).Good G := C.root_good.mul ((C.rate_good.mul (hw.sub C.speed_good)).add hw.dirR)
  obtain ⟨e₁, he₁, h₁⟩ := hs.exists_trace_tangent hw
  obtain ⟨e₂, he₂, h₂⟩ := hs.exists_outerPhaseLayer_rise hT
  obtain ⟨e₃, he₃, h₃⟩ := exists_outerPhaseLayer_small hG (half_pos hτ)
  obtain ⟨e₄, he₄, h₄⟩ := exists_outerPhaseLayer_small hw one_pos
  obtain ⟨e₅, he₅, h₅⟩ := hT.gap_lower
  refine ⟨min (min e₁ e₂) (min e₃ (min e₄ e₅)), by positivity, ?_⟩
  intro k hk q hq x hx h Γ u₀
  obtain ⟨⟨p₁, p₂⟩, p₃⟩ := h₁ k (hk.trans ((min_le_left _ _).trans (min_le_left _ _))) q hq
  obtain ⟨r₁, r₂, -⟩ := h₂ k (hk.trans ((min_le_left _ _).trans (min_le_right _ _))) q hq
  have g₁ := (h₃ k (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) q hq).1
  have g₂ := (h₄ k (hk.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) q hq).1
  -- The leading velocity.
  have hΓ : c ≤ Γ := h₅ k.1 (hk.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    q.1.2 hq.1.2 q.2
  have hΓ₀ : 0 < Γ := hc.trans_le hΓ
  have hu₀ : 0 < u₀ := C.gap_prop.root_pos hq
  have hu₁ : u₀ ≤ Real.exp (|hi| / c) := by
    refine (layer_root_le_exp hΓ₀).trans (Real.exp_le_exp.mpr ?_)
    have k₁ : q.1.1 < hi := hq.1.1.2
    have k₂ : 0 ≤ |hi| := abs_nonneg hi
    rcases le_total q.1.1 0 with k₃ | k₃
    · exact (div_nonpos_of_nonpos_of_nonneg k₃ hΓ₀.le).trans (div_nonneg k₂ hc.le)
    · exact div_le_div₀ k₂ (k₁.le.trans (le_abs_self hi)) hc hΓ
  have hrate : C.root k q * C.rate k q = u₀ / (Γ + u₀) := (div_eq_mul_inv _ _).symm
  -- The quotient of the radial derivatives.
  set b := fderiv ℝ (hs.graph.outerPhaseLayerSlope w k) q seedTaperNull /
    fderiv ℝ (hs.graph.rise k) q seedTaperNull with hb
  have hquot : |2 * b - u₀ / (Γ + u₀)| ≤ τ := by
    have k₁ := SeedTaperGraph.outerPhaseLayer_quotient (g := hs.graph) hd hw hq
    have k₂ := hd k q hq
    have k₃ : |(1 + (𝔸).eps ((𝔸).base k) * C.speed k q)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith only [k₂])), inv_le_comm₀ (by linarith only [k₂]) two_pos]
      linarith only [k₂]
    rw [hb, k₁]
    change |C.root k q * C.rate k q + (1 + (𝔸).eps ((𝔸).base k) * C.speed k q)⁻¹ * (S.eps (S.base k.1) * G k q) -
      u₀ / (Γ + u₀)| ≤ τ
    rw [hrate, add_sub_cancel_left, abs_mul]
    refine (mul_le_mul k₃ g₁ (abs_nonneg _) two_pos.le).trans (le_of_eq ?_)
    ring
  have hlog : 0 < u₀ / (Γ + u₀) ∧ u₀ / (Γ + u₀) < 1 := by
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith only [hΓ₀]
  have hb₁ : |b| ≤ 1 := by
    obtain ⟨k₁, k₂⟩ := abs_le.mp hquot
    rw [abs_le]
    constructor <;> linarith only [k₁, k₂, hlog.1, hlog.2, hτ₁]
  have hV : |hs.graph.outerPhaseLayerSlope w k q| ≤ Real.exp (|hi| / c) := by
    change |-(1 / 2) * (C.root k q * (1 + S.eps (S.base k.1) * w k q))| ≤ _
    have k₁ : |1 + S.eps (S.base k.1) * w k q| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      linarith only [g₂]
    have k₂ : |C.root k q| ≤ Real.exp (|hi| / c) := by
      rw [abs_of_pos hu₀]
      exact hu₁
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have k₃ := mul_le_mul k₂ k₁ (abs_nonneg _) (Real.exp_pos _).le
    linarith only [k₃]
  have hBr := hs.graph.rise_good.reg.contDiffAt hq
  have hPr := (SeedTaperGraph.outerPhaseLayerValue_good (g := hs.graph) hw).reg.contDiffAt hq
  have hVr := (SeedTaperGraph.outerPhaseLayerSlope_good (g := hs.graph) hw).reg.differentiableAt hq
  obtain ⟨a₁, a₂⟩ := outerPhaseLayer_two (ε := S.eps (S.base k.1)) (hBr.of_le (by simp)) (hPr.of_le (by simp))
    ((SeedTaperGraph.contDiffAt_outerPhaseLayerLift (g := hs.graph) hd hw hq).of_le (by simp)) hVr
      (SeedTaperGraph.outerPhaseLayerLift_trace (g := hs.graph) hd hq)
        (SeedTaperGraph.outerPhaseLayerLift_slope (g := hs.graph) hd hw hq)
          (SeedTaperGraph.outerPhaseLayer_rise_neg (g := hs.graph) hd k q hq).ne
            (show 0 ≤ |BB 1| + 1 by positivity) (show 0 ≤ |BB 2| + 1 by positivity) hV hb₁ p₁ p₂ p₃ r₁ r₂ hx
  refine ⟨a₁, ⟨hΓ, hu₀, hu₁⟩, ?_⟩
  change |2 * fderiv ℝ (fderiv ℝ fun x ↦ hs.graph.outerPhaseLayerLift w k
    (outerPhaseLayerPoint (S.eps (S.base k.1)) x)) x (1, 0) (1, 0) - u₀ / (Γ + u₀)| ≤ τ
  rw [a₂]
  exact hquot

end SeedTaperTraces

end NLW
