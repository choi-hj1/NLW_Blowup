module

public import NLW.Acoustic.GraphTrialSeedFixedPoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith

/-! # A Neumann right inverse for the joined seed operator

The fixed-point theorem `exists_seedJoined_fixedPoint_of_chirp_slack` consumes
a right inverse of the perturbed joined operator `A + D v + δ • C v` on the
localized trial ball together with high, low, difference and injectivity
inputs. Here the right inverse is constructed by a Neumann series from a
frozen right inverse `Gi` of the common linear part `A`, and each consumed
input is derived, in the exact form consumed, from estimates on the frozen
operator and on the perturbations.
-/

public section

open Filter Function Metric Set MeasureTheory

namespace NLW

section NeumannSeed

variable {S I T B G Q : Type*} [Fintype S] {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

private theorem seed_neumann_half [CompleteSpace Q] (P : Q →L[ℝ] Q) (hP : ‖P‖ ≤ 1 / 2) :
    (1 - P) * (∑' n : ℕ, P ^ n) = 1 ∧ ‖∑' n : ℕ, P ^ n‖ ≤ 2 := by
  have ht : ‖P‖ < 1 := hP.trans_lt (by norm_num)
  refine ⟨mul_neg_geom_series P ht, ?_⟩
  have hinv : (1 - ‖P‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith only [hP])
  have hone : ‖(1 : Q →L[ℝ] Q)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hb := tsum_geometric_le_of_norm_lt_one P ht
  norm_num at hinv
  linarith only [hone, hinv, hb]

/-- The Neumann right inverse of `A + Dc v + δ • Cc v`, built from a right
inverse `Gi` of `A` and applied to the source `j f`. -/
@[expose] noncomputable def seedJoinedNeumannInverse (Gi : Q →L[ℝ] Slots) (j : G →L[ℝ] Q)
    (Dc Cc : Slots → Slots →L[ℝ] Q) (δ : ℝ) (v : Slots) (f : G) : Slots :=
  Gi ((∑' n : ℕ, (-((Dc v + δ • Cc v).comp Gi)) ^ n) (j f))

/-- Right inverse property (`hsolve` of `exists_seedJoined_fixedPoint_of_chirp_slack`). -/
theorem seedJoinedNeumannInverse_solve [CompleteSpace Q]
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (r : ℝ)
    (j : G →L[ℝ] Q) (A : Slots →ₗ[ℝ] Q) (Dc Cc : Slots → Slots →L[ℝ] Q) (Gi : Q →L[ℝ] Slots)
    {δmax : ℝ} (hAG : ∀ y, A (Gi y) = y)
    (hsmall : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ‖(Dc v + δ • Cc v).comp Gi‖ ≤ 1 / 2) :
    ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ f,
      (A + (Dc v : Slots →ₗ[ℝ] Q) + δ • (Cc v : Slots →ₗ[ℝ] Q))
        (seedJoinedNeumannInverse Gi j Dc Cc δ v f) = j f := by
  intro δ hδ v hv f
  have hT : ‖-((Dc v + δ • Cc v).comp Gi)‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact hsmall δ hδ v hv
  obtain ⟨hleft, -⟩ := seed_neumann_half _ hT
  set Nn := ∑' n : ℕ, (-((Dc v + δ • Cc v).comp Gi)) ^ n
  have hh : Nn (j f) - -(((Dc v + δ • Cc v).comp Gi) (Nn (j f))) = j f :=
    DFunLike.congr_fun hleft (j f)
  rw [sub_neg_eq_add] at hh
  change Nn (j f) + (Dc v (Gi (Nn (j f))) + δ • Cc v (Gi (Nn (j f)))) = j f at hh
  change A (Gi (Nn (j f))) + Dc v (Gi (Nn (j f))) + δ • Cc v (Gi (Nn (j f))) = j f
  rw [hAG, add_assoc]
  exact hh

/-- Preservation of the trace and derivative tests, and the high bound
(`hhigh` of `exists_seedJoined_fixedPoint_of_chirp_slack`), with
`high = g₀ * (2 * ‖j‖)`. -/
theorem seedJoinedNeumannInverse_high [CompleteSpace Q]
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (r : ℝ)
    (j : G →L[ℝ] Q) (Dc Cc : Slots → Slots →L[ℝ] Q) (Gi : Q →L[ℝ] Slots)
    {δmax g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hGdir : ∀ y, forget (Gi y) ∈ dirichlet) (hGtest : ∀ y t, tests t (Gi y) = 0)
    (hGhigh : ∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤ g₀ * ‖y‖)
    (hsmall : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ‖(Dc v + δ • Cc v).comp Gi‖ ≤ 1 / 2) :
    ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ f,
      forget (seedJoinedNeumannInverse Gi j Dc Cc δ v f) ∈ dirichlet ∧
        (∀ t, tests t (seedJoinedNeumannInverse Gi j Dc Cc δ v f) = 0) ∧
        ∀ i, seedJoinedCenterNorm weight i (seedJoinedNeumannInverse Gi j Dc Cc δ v f) ≤
          g₀ * (2 * ‖j‖) * ‖f‖ := by
  intro δ hδ v hv f
  refine ⟨hGdir _, fun t ↦ hGtest _ t, fun i ↦ (hGhigh i _).trans ?_⟩
  have hT : ‖-((Dc v + δ • Cc v).comp Gi)‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact hsmall δ hδ v hv
  obtain ⟨-, hn⟩ := seed_neumann_half _ hT
  set Nn := ∑' n : ℕ, (-((Dc v + δ • Cc v).comp Gi)) ^ n
  have h₁ : ‖Nn (j f)‖ ≤ 2 * (‖j‖ * ‖f‖) :=
    (Nn.le_opNorm _).trans (mul_le_mul hn (j.le_opNorm f) (norm_nonneg _) zero_le_two)
  calc g₀ * ‖Nn (j f)‖ ≤ g₀ * (2 * (‖j‖ * ‖f‖)) := mul_le_mul_of_nonneg_left h₁ hg₀
    _ = g₀ * (2 * ‖j‖) * ‖f‖ := by ring

/-- Low inverse bound (`hlow` of `exists_seedJoined_fixedPoint_of_chirp_slack`)
from a frozen bound for `A` and a perturbation absorbed into half the low norm. -/
theorem seedJoined_low_of_frozen
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (r : ℝ)
    (N : B → ℝ) (A : Slots →ₗ[ℝ] Q) (D C : Slots → Slots →ₗ[ℝ] Q)
    {δmax low₀ : ℝ} (hlow₀ : 0 ≤ low₀) (hA : ∀ u, N (forget u) ≤ low₀ * ‖A u‖)
    (hP : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
      low₀ * ‖(D v + δ • C v) u‖ ≤ N (forget u) / 2) :
    ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
      N (forget u) ≤ (2 * low₀) * ‖(A + D v + δ • C v) u‖ := by
  intro δ hδ v hv u
  have he : A u = (A + D v + δ • C v) u - (D v + δ • C v) u := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    abel
  have h₁ := hA u
  have h₂ := hP δ hδ v hv u
  rw [he] at h₁
  have h₃ := mul_le_mul_of_nonneg_left
    (norm_sub_le ((A + D v + δ • C v) u) ((D v + δ • C v) u)) hlow₀
  rw [mul_add] at h₃
  linarith only [h₁, h₂, h₃]

/-- Operator-difference bound on the ball (`hD`, `hC` of
`exists_seedJoined_fixedPoint_of_chirp_slack`) from a Lipschitz bound linear
in the output, using the reference center to bound `‖u‖ ≤ r`. -/
theorem seedJoined_difference_of_lipschitz
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖) (r : ℝ)
    (N : B → ℝ) (hN : ∀ z, ‖z‖ ≤ N z) (Op : Slots → Slots →ₗ[ℝ] Q) {K : ℝ} (hK : 0 ≤ K)
    (hOp : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
        ‖(Op w - Op v) u‖ ≤ K * N (forget (v - w)) * ‖u‖) :
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r,
        ∀ u ∈ seedJoinedTrialBall forget dirichlet tests weight r,
          ‖(Op w - Op v) u‖ ≤ (K * r) * N (forget (v - w)) := by
  intro v hv w hw u hu
  have hur : ‖u‖ ≤ r := (norm_le_seedJoinedCenterNorm_of_ref weight ref href u).trans (hu.2.2 ref)
  have hKN : 0 ≤ K * N (forget (v - w)) := mul_nonneg hK ((norm_nonneg _).trans (hN _))
  calc _ ≤ K * N (forget (v - w)) * ‖u‖ := hOp v hv w hw u
    _ ≤ K * N (forget (v - w)) * r := mul_le_mul_of_nonneg_left hur hKN
    _ = (K * r) * N (forget (v - w)) := by ring

/-- Low-projection injectivity on the ball (`hinj` of
`exists_seedJoined_fixedPoint_of_chirp_slack`): it suffices that a field with
zero low slots and vanishing derivative tests is zero. -/
theorem seedJoined_injOn_of_ker
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (r : ℝ)
    (hker : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) :
    Set.InjOn forget (seedJoinedTrialBall forget dirichlet tests weight r) := by
  intro u hu v hv h
  refine sub_eq_zero.mp (hker (u - v) (by rw [map_sub, h, sub_self]) fun t ↦ ?_)
  rw [map_sub, hu.2.1 t, hv.2.1 t, sub_self]

/-- **The exact phase for small damping** (Section 6.1): the fixed point of
`exists_seedJoined_fixedPoint_of_chirp_slack` for the Neumann right inverse of `A + Dc v + δ • Cc
v`, with the consumed inputs derived from the frozen right inverse `Gi` of `A`, a frozen low bound
for `A`, Lipschitz bounds for the perturbations and a kernel condition. Still assumed as hypotheses:
perturbation-size control (absorption of the perturbation into half the low norm, and smallness of
the perturbation composed with `Gi`); Lipschitz differences alone do not give it. -/
theorem exists_seedJoined_fixedPoint_of_frozen_inverse [∀ j, CompleteSpace (E j)]
    [CompleteSpace B] [CompleteSpace Q]
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (hclosed : IsClosed (dirichlet : Set B)) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r)
    (N : B → ℝ) (M : ℝ) (hN : ∀ z, ‖z‖ ≤ N z) (hM : ∀ z, N z ≤ M * ‖z‖)
    (j : G →L[ℝ] Q) (A : Slots →ₗ[ℝ] Q) (Dc Cc : Slots → Slots →L[ℝ] Q)
    (Gi : Q →L[ℝ] Slots) (g s : G)
    {δmax g₀ low₀ KD KC : ℝ} (hδmax : 0 < δmax) (hg₀ : 0 ≤ g₀) (hlow₀ : 0 ≤ low₀)
    (hKD : 0 ≤ KD) (hKC : 0 ≤ KC)
    (hsource : g₀ * (2 * ‖j‖) * ‖g‖ ≤ r / 2) (hbase : 2 * low₀ * (KD * r) ≤ 1 / 4)
    (hAG : ∀ y, A (Gi y) = y)
    (hGdir : ∀ y, forget (Gi y) ∈ dirichlet) (hGtest : ∀ y t, tests t (Gi y) = 0)
    (hGhigh : ∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤ g₀ * ‖y‖)
    (hsmall : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ‖(Dc v + δ • Cc v).comp Gi‖ ≤ 1 / 2)
    (hA : ∀ u, N (forget u) ≤ low₀ * ‖A u‖)
    (hP : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
      low₀ * ‖(Dc v + δ • Cc v) u‖ ≤ N (forget u) / 2)
    (hDlip : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
        ‖(Dc w - Dc v) u‖ ≤ KD * N (forget (v - w)) * ‖u‖)
    (hClip : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
        ‖(Cc w - Cc v) u‖ ≤ KC * N (forget (v - w)) * ‖u‖)
    (hker : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) :
    ∃ δstar > 0, ∀ δ, |δ| ≤ δstar →
      ∃ u ∈ seedJoinedTrialBall forget dirichlet tests weight r,
        seedJoinedNeumannInverse Gi j Dc Cc δ u (g + δ • s) = u ∧
          (A + (Dc u : Slots →ₗ[ℝ] Q) + δ • (Cc u : Slots →ₗ[ℝ] Q)) u = j (g + δ • s) := by
  have hhigh₀ : 0 ≤ g₀ * (2 * ‖j‖) := mul_nonneg hg₀ (mul_nonneg zero_le_two (norm_nonneg _))
  have key := exists_seedJoined_fixedPoint_of_chirp_slack forget dirichlet hclosed tests weight
    ref href r hr N M hN hM j A (fun v ↦ (Dc v : Slots →ₗ[ℝ] Q)) (fun v ↦ (Cc v : Slots →ₗ[ℝ] Q))
    (seedJoinedNeumannInverse Gi j Dc Cc) g s (extra := KC * r) hδmax hhigh₀
    (mul_nonneg zero_le_two hlow₀) hsource hbase
  refine key (seedJoinedNeumannInverse_solve forget dirichlet tests weight r j A Dc Cc Gi hAG hsmall)
    (seedJoinedNeumannInverse_high forget dirichlet tests weight r j Dc Cc Gi hg₀ hGdir hGtest
      hGhigh hsmall)
    (seedJoined_low_of_frozen forget dirichlet tests weight r N A _ _ hlow₀ hA
      (fun δ hδ v hv u ↦ hP δ hδ v hv u))
    (seedJoined_difference_of_lipschitz forget dirichlet tests weight ref href r N hN _ hKD
      (fun v hv w hw u ↦ hDlip v hv w hw u))
    (seedJoined_difference_of_lipschitz forget dirichlet tests weight ref href r N hN _ hKC
      (fun v hv w hw u ↦ hClip v hv w hw u))
    (seedJoined_injOn_of_ker forget dirichlet tests weight r hker)

end NeumannSeed

end NLW
