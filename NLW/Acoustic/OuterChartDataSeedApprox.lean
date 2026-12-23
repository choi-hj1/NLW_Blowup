module

public import NLW.Acoustic.OuterChartDataLayerNear
public import NLW.Acoustic.OuterChartDataSeedTransition
public import NLW.Acoustic.OuterChartDataReindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model residual of the transition approximation

Section 4.2, (4.10), Section 3.3, (3.24), and Section 4.3. This file states the hypotheses that the
inward potential has a small model residual near `κ = 1` and that the chart radii are small compared
with those of the spheres. Under the hypotheses of `exists_outerChart_model_eq`, the residual of the
model equation for the inward potential plus the layer potential, on the graphs, is `ε^m` times a
function of the class. The flat equation and the metric term of the chart are treated in
`OuterChartDataSeedLayerApprox`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K}

/-- The residual of the inward potential in the model equation on the spheres is `ε^m` times
a function of the class, for `κ = 1 + ε x` with `|x| < 2`, over all charts; the constant term
of the equation is `ε² ℓ`. This is the statement that the inward potential solves the
equation to order `m` near `κ = 1`, with all derivatives in `x`, the chart position and the
angles. -/
@[expose] def OuterChartInwardResidual (T : SeedTaperTraces S) (ℓ : ℝ) (m : ℕ) : Prop :=
  ∃ E, S.Good E ∧ ∀ k, ∀ q ∈ S.dom k, S.model (fun i ↦ S.eps i ^ 2 * ℓ) T.inward k
    ((1 + S.eps (S.base k) * q.1.1, q.1.2), q.2) = S.eps (S.base k) ^ m * E k q

/-- The squares of the chart radii `r` divided by those of the radii of the spheres are
smaller than every power of `ε` over a family of charts. -/
@[expose] def OuterChartFlatScale {P : Type*} (S : SeedTaperAtlas ι K) (j : P → K) (r : P → ℝ) :
    Prop :=
  ∀ a : ℕ, ∃ C, ∀ i, r i ^ 2 / S.radius (S.base (j i)) ^ 2 ≤ C * S.eps (S.base (j i)) ^ a

variable {T : SeedTaperTraces S} {M hi ε₀ R : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- Functions of the class of the layer are bounded near an initial radius. -/
theorem SeedTaperClass.outerChart_layer_band {F : 𝕂 → Lift → ℝ}
    (hF : SeedTaperClass (𝔸).toSeedTaperWindow F) (hR : 2 ≤ R) (hRhi : R + 1 ≤ hi)
    {P : Type*} (j : P → 𝕂) : OuterChartBandBounded R (fun i ↦ S.disk (j i).1)
      fun i q ↦ F (j i) (outerChartLiftPoint q) := fun n ↦
  OuterChartJetBounded.reindex (hF.outerChart_bounded (lo := R - 1) (hi := R + 1) (fun k ↦ by
    have h₁ : (𝔸).lo k < -1 := (𝔸).lo_lt k
    linarith) hRhi n) j

variable {N Λ : ℕ} {ℓ : ℝ} {m J : ℕ}

/-- The potential of the transition approximation along the graphs. -/
@[expose] def outerChartSeedTrace (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ) (k : 𝕂)
    (q : OuterChartPoint) : ℝ :=
  T.inward k.1 ((1 + S.eps (S.base k.1) ^ 2 * T.rise ε₀ k (outerChartLiftPoint q), q.2.1), q.2.2) +
    S.eps (S.base k.1) ^ 4 * (hs.coeff.root k (outerChartLiftPoint q) *
      hs.coeff.pot w k (outerChartLiftPoint q))

private theorem layer_algebra {e₂ x y z : ℝ} (a u G s v r : ℝ) (h : e₂ * x = y * z) :
    y * a - e₂ * u * (x * G) * (s⁻¹ * (v⁻¹ * r⁻¹)) = y * (a - z * (u * G) * (s⁻¹ * (v⁻¹ * r⁻¹))) := by
  linear_combination -(u * G * (s⁻¹ * (v⁻¹ * r⁻¹))) * h

/-- The residual of the model equation for the transition approximation on the graphs. -/
theorem exists_outerChart_model_eq (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) (hin : OuterChartInwardResidual T ℓ m) (hm : m ≤ J + 2)
    (hres : ∃ G, (𝔸).Good G ∧ ∀ k, ∀ q ∈ (𝔸).dom k,
      hs.coeff.res w k q = S.eps (S.base k.1) ^ J * G k q) {t : ℝ}
    (ht : ∀ k : 𝕂, S.eps (S.base k.1) ≤ t → ∀ q ∈ (𝔸).dom k,
      1 / 4 ≤ hs.graph.outerChartVel w k q) :
    ∃ E, SeedTaperClass (𝔸).toSeedTaperWindow E ∧ ∀ k : 𝕂, S.eps (S.base k.1) ≤ t →
      ∀ q ∈ (𝔸).dom k, (𝔸).model (fun i ↦ S.eps i.1 ^ 2 * ℓ) (hs.graph.outerChartField w) k
        (hs.graph.map k q) = S.eps (S.base k.1) ^ m * E k q := by
  obtain ⟨E₀, hE₀, hEe⟩ := hin
  obtain ⟨G, hG, hGe⟩ := hres
  obtain ⟨U, hU, hUe⟩ := hs.graph.exists_outerChartVel_inv hw ht
  have hV : (𝔸).Good fun k q ↦ 1 + (𝔸).eps ((𝔸).base k) * hs.coeff.velocity k q :=
    (SeedTaperAtlas.Good.const _ 1).add
      ((SeedTaperAtlas.Good.eps _).mul hs.coeff.velocity_good)
  have hVi := hV.inv (by norm_num) hs.velocity_le
  have hSi := hs.coeff.speed_one_good.inv (by norm_num) hs.speed_le
  refine ⟨_, ((hs.in_good hE₀).sub (((SeedTaperAtlas.Good.eps_pow (𝔸) (J + 2 - m)).mul
    (hs.coeff.root_good.mul hG)).mul (hSi.mul (hVi.mul hU)))).1, fun k hk q hq ↦ ?_⟩
  have hv₀ : 1 + S.eps (S.base k.1) * hs.coeff.velocity k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hs.velocity_le k q hq)).ne'
  have hv₁ : hs.graph.outerChartVel w k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (ht k hk q hq)).ne'
  have h₁ := SeedTaperGraph.outerChartField_model (g := hs.graph) hs.speed_le hw
    (fun i ↦ S.eps i.1 ^ 2 * ℓ) hq hv₀ hv₁
  have h₂ : (𝔸).model (fun i ↦ S.eps i.1 ^ 2 * ℓ) hs.graph.inward k (hs.graph.map k q) =
      S.eps (S.base k.1) ^ m * S.evalAt E₀ (T.inArg ε₀) k q := by
    have h₃ := hEe k.1 _ (hs.in_mem hq)
    have h₄ := SeedTaperTraces.graph_point_eq (T := T) k q
    change S.model _ T.inward k.1
      ((1 + S.eps (S.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) = _ at h₃
    rw [h₄] at h₃
    exact h₃
  have h₅ : hs.coeff.dens ((𝔸).one w) k q = (1 + S.eps (S.base k.1) * hs.coeff.velocity k q) *
      hs.graph.outerChartVel w k q := rfl
  rw [h₁, h₂, h₅, hGe k q hq, hUe k hk q, mul_inv, mul_inv]
  have h₆ : S.eps (S.base k.1) ^ 2 * S.eps (S.base k.1) ^ J =
      S.eps (S.base k.1) ^ m * S.eps (S.base k.1) ^ (J + 2 - m) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  exact layer_algebra _ _ _ _ _ _ h₆

end NLW
