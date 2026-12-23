module

public import NLW.Acoustic.FinalAssemblyHistory
public import NLW.Acoustic.FinalPhaseBoundsJoin
public import NLW.Acoustic.FinalPhasePrimitiveRegion
import NLW.Acoustic.OuterPhaseExpandTaper
import NLW.Acoustic.OuterPhaseLayerAt
import NLW.Acoustic.OuterPhaseLayerClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The first two properties of the final phase facts

Theorem 2, (2.7), (2.8) and (2.9), in the form of `FinalAssemblyPhaseFacts`: for a function with
angles of the period one which is close to the references of Section 6.3 in the sense of
`FinalPhaseRegionAt`, in the parameters of the joined problem.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × ℝ × Space

/-- The bounds `RayPhaseBounds` hold with a larger constant `C'` and a smaller constant `c'` in the sign, for `ε ≥ 0`, `Λ > 0` and
`C > 0`. -/
theorem RayPhaseBounds.finalPhaseBounds_mono {ι : Type*} {J K ε Λ d C C' c c' : ℝ} {rate : Angles}
    {center : ι → Metric.sphere (0 : Space) J} {G : Cover → ℝ} (h : RayPhaseBounds J K ε Λ d C c rate center G)
    (hε : 0 ≤ ε) (hΛ : 0 < Λ) (hC : 0 < C) (hCC : C ≤ C') (hc : c' ≤ c) :
    RayPhaseBounds J K ε Λ d C' c' rate center G where
  regular := h.regular
  near θ κ hκ n := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.near θ κ hκ n
    exact ⟨(one_div_le_one_div_of_le hC hCC).trans h₁, h₂.trans hCC, h₃.trans hCC,
      h₄.trans (div_le_div_of_nonneg_right hCC (by positivity)),
      h₅.trans (div_le_div_of_nonneg_right hCC hΛ.le)⟩
  near_sign θ κ hκ n y hy hO := (h.near_sign θ κ hκ n y hy hO).trans
    (neg_le_neg (mul_le_mul_of_nonneg_right hc (sq_nonneg ε)))
  far θ κ hκ n := by
    have hκ₀ : 0 < κ := two_pos.trans_le hκ.1
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.far θ κ hκ n
    exact ⟨(one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hCC hκ₀.le)).trans h₁,
      h₂.trans (div_le_div_of_nonneg_right hCC hκ₀.le), h₃, h₄,
      h₅.trans (div_le_div_of_nonneg_right hCC (by positivity))⟩
  slow θ κ hκ n := by
    have hp (s : ℝ) : 0 ≤ Λ ^ s := (Real.rpow_pos_of_pos hΛ s).le
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.slow θ κ hκ n
    refine ⟨h₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hε) (hp _)),
      h₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hε) (hp _)),
      h₃.trans (div_le_div_of_nonneg_right hCC (hp _)), h₄.trans (div_le_div_of_nonneg_right hCC (hp _)),
      fun Y e hY he ↦ (h₅ Y e hY he).trans ?_, h₆.trans (div_le_div_of_nonneg_right hCC (by positivity))⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCC (hp _))
      (norm_nonneg Y)) (norm_nonneg e)

/-- The bounds for the packet centers on the sphere of a radius which is equal to the one of the packets. -/
private theorem bounds_center {N Λ' : ℕ} {aStar J J' D d K ε Λ C c : ℝ} (e : J = J')
    (P : InwardPacketData N Λ' aStar J D d) {rate : Angles} {G : Cover → ℝ}
    (h : RayPhaseBounds J K ε Λ d C c rate (raySeedCenter P) G) :
    RayPhaseBounds J' K ε Λ d C c rate (finalAssemblyCenter e P) G := by
  subst e
  exact h

namespace SeedTaperHistory

/-- **The first two properties of `FinalAssemblyPhaseFacts` for a function close to its references.** There is a numerical `Λ₀` such
that the following holds for `N ≥ 56033280` and `Λ ≥ Λ₀`. Fix the order `j ≥ 6` and the constants `Q, D ≥ 0` of the matched outgoing
solutions; then there is `Rmin ≥ 1`. Fix `R₀ ≥ Rmin`, the constants `Cs ≥ 0`, `Rs ≥ 1`, `Γ₁ > 0` of the slow solution, the bounds `BB` and
`c > 0` of the traces and the right end `hi`; then there is `c₀ > 0`. None of these depends on a history. Let a history with `d ≥ 60` and
`ℓ > 0`, traces with the bounds `BB` and `c`, a layer and families `I`, `μ` of chart data be given. For all small `ε`, depending on them, for
parameters `q` of the joined problem which belong to `u`, for `C ≥ 80 · 491520⁹`, `0 < 2 cs ≤ c₀` and `ϱ ≤ 1`, let `graph` be a function of the
height, of angles of the period one and of the position. Hypotheses: it is twice differentiable at the unit directions for
`-1/4 ≤ κ ≤ K`; it is close to the tapered inward potential for `1 + ε^(1/8) ≤ κ ≤ K`; and at every point below it is close to a
reference with `FinalPhaseRegionAt`. Then in the units of the angles of the period `2 π` it satisfies `RayPhaseBounds` with the constants
`C / 2` and `2 cs`, and the strict bounds `-2 / κ² < R_κ < -1 / (2 κ²)` for `2 ≤ κ ≤ K`. -/
theorem exists_finalPhaseBounds_facts : ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → Λ₀ ≤ Λ →
    ∀ {j : ℕ} {Q D : ℝ}, 6 ≤ j → 0 ≤ Q → 0 ≤ D → ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin,
      ∀ {Cs Rs Γ₁ : ℝ}, 0 ≤ Cs → 1 ≤ Rs → 0 < Γ₁ → ∀ {BB : ℕ → ℝ} {c hi : ℝ}, 0 < c → ∃ c₀ > (0 : ℝ),
        ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 60 ≤ d →
          0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas} {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
            {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
            {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
            (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w), T.SeedInnerBounds BB c →
            ∀ {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ},
              OuterChartInputBounds (fun i ↦ (g i).1.eps) I → (∀ i, ContDiff ℝ ∞ (μ i)) →
              (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) → ∃ δ₀ > (0 : ℝ), ∀ (u : H.Index)
                (hu : H.family.atlas.eps u ≤ ε₀), u.eps < δ₀ → ∀ (q : JoinedParams) (hm : H.SeedSourceMatch u q),
                ∀ C ≥ 80 * outerPhaseExpandConst ^ 3, ∀ cs > (0 : ℝ), 2 * cs ≤ c₀ → ∀ ϱ ≤ (1 : ℝ), ∀ graph : Phys → ℝ,
                (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  ContDiffAt ℝ 2 graph (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
                  OuterPhaseExpandClose u.radius u.eps graph (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
                (∀ (θ : Angles), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
                  ∃ ref : Phys → ℝ,
                    OuterPhaseExpandClose u.radius u.eps graph ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
                      H.FinalPhaseRegionAt hs hw BB I g μ j Q D R₀ Cs Rs Γ₁ ϱ u hu ref θ κ n) →
                let G₀ : Cover → ℝ := rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x ↦ graph (x.2.1, x.1, x.2.2)
                RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d (C / 2) (2 * cs) (q.ε⁻¹ • angularTime N)
                    (finalAssemblyCenter hm.radius.symm (H.packet u)) G₀ ∧
                  ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) q.K, ∀ n : UnitSphere,
                    let R := phaseGraphRadial (rayGeomSlice (q.ε⁻¹ • angularTime N) θ G₀)
                    let x : ℝ × ℝ × Space := (0, κ, (n : Space))
                    (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R x (0, 1, 0) ∧ fderiv ℝ R x (0, 1, 0) < -(1 / (2 * κ ^ 2)) := by
  obtain ⟨Λ₀, hΛ₀, h⟩ := exists_finalPhaseBounds_of_references Tan
  refine ⟨Λ₀, hΛ₀, ?_⟩
  intro N Λ hN hΛ hN' hΛ' j Q D hj hQ hD
  obtain ⟨Rmin, hRmin, h⟩ := h (hN := hN) (hΛ := hΛ) hN' hΛ' hj hQ hD
  refine ⟨Rmin, hRmin, ?_⟩
  intro R₀ hR₀ Cs Rs Γ₁ hCs hRs hΓ₁ BB c hi hc
  have hA := outerPhaseLayerConst_nonneg BB c hi
  have hc₁ := one_le_outerPhaseLayerMapConst N Λ
  obtain ⟨c₀, hc₀, h⟩ := h R₀ hR₀ hCs hRs hΓ₁ hA hc₁ hc (Real.exp_pos (|hi| / c)).le
  refine ⟨c₀, hc₀, ?_⟩
  intro aStar d r H hd hℓ T M ε₀ hM hhi hε₀ hs w hw hT P I g μ hI hμ hμb
  obtain ⟨ε₁, hε₁, hlayer⟩ := H.exists_outerPhaseExpandLayerAt hs hw hc hT
  obtain ⟨δ₁, hδ₁, h⟩ := h c₀ hc₀ le_rfl H hd hℓ g hI hμ hμb
  refine ⟨min ε₁ δ₁, lt_min hε₁ hδ₁, ?_⟩
  intro u hu huδ q hm C hC cs hcs hcs₀ ϱ hϱ graph hreg hupper hlower G₀
  have hRs₀ : 0 < Rs := zero_lt_one.trans_le hRs
  obtain ⟨hbounds, hfar⟩ := h u (huδ.trans_le (min_le_right _ _)) graph hreg hupper fun θ κ hκ n ↦ by
    obtain ⟨ref, hclose, hreg'⟩ := hlower θ κ hκ n
    refine ⟨ref, hclose, ?_⟩
    rcases hreg' with ⟨hκ₁, rfl⟩ | ⟨rfl, h₁, h₂⟩ | ⟨-, -, hslow⟩ | ⟨-, hchart⟩
    · exact Or.inl (H.outerPhaseExpandLayerAt_tapered Tan hA (zero_le_one.trans hc₁) hc (Real.exp_pos _).le θ
        ((H.start_mem u).2.trans hκ₁) n)
    · exact Or.inl (hlayer u hu (huδ.trans_le (min_le_left _ _)).le θ κ n h₁ h₂)
    · exact Or.inr (Or.inl (hslow.slowAt hRs₀ hϱ))
    · exact Or.inr (Or.inr hchart)
  have hrates : seedTaperRates N = angularTime N := seedTaperRates_eq_angularTime N
  have hG₀ : G₀ = outerPhaseExpandSeed graph := rfl
  rw [hG₀, hm.eps, hm.cut, ← hrates]
  have hΛ₁ : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hconst : outerPhaseConstant outerPhaseExpandConst ≤ C / 2 := by
    unfold outerPhaseConstant
    linarith only [hC]
  have hpos : 0 < outerPhaseConstant outerPhaseExpandConst := by
    have := one_le_outerPhaseExpandConst
    unfold outerPhaseConstant
    positivity
  exact ⟨bounds_center hm.radius.symm (H.packet u)
    (hbounds.finalPhaseBounds_mono u.eps_pos.le hΛ₁ hpos hconst hcs₀), hfar⟩

end SeedTaperHistory

end NLW
