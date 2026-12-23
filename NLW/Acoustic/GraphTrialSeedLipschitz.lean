module

public import NLW.Acoustic.GraphTrialSeedOperator
import Mathlib.Tactic.Linarith

/-! # Lipschitz dependence of the joined seed fixed point on the damping

On a subset (in particular a closed ball) of a normed space, a family of
half-contractions `T δ` satisfying `‖T δ x - T 0 x‖ ≤ C * δ` has fixed points
satisfying `‖x δ - x 0‖ ≤ 2 * C * δ`.

The same triangle-inequality estimate in the localized low norm `N` applies to
the joined trial iteration of `exists_seedJoined_fixedPoint_of_chirp_slack`
(`GraphTrialSeedFixedPoint.lean`) and to the Neumann right inverse of
`exists_seedJoined_fixedPoint_of_frozen_inverse`
(`GraphTrialSeedOperator.lean`). For a fixed background source `g`, chirp
source `s`, and operator `A + D v + δ • C v`, subtracting the undamped and
damped right-inverse equations cancels `A + D v` and `j g`, leaving a
perturbation of size `O(|δ|)`. This gives a Lipschitz bound on the fixed-point
family `u δ` feeding the `ball_lipschitz` field of `SeedDampingFamily`
(`GraphTrialSeedFamily.lean`).
-/

public section

open Filter Function Metric Set MeasureTheory

namespace NLW

section AbstractLipschitz

/-- Fixed points of half-contractions satisfy a Lipschitz bound in the parameter:
if `T δ` is a `(1 / 2)`-contraction on `s` and `‖T δ y - T 0 y‖ ≤ C * d` on `s`,
then any fixed points `x 0, x δ ∈ s` satisfy `‖x δ - x 0‖ ≤ 2 * C * d`. -/
theorem norm_fixedPoint_sub_le_of_half_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (T : ℝ → E → E) (x : ℝ → E) {δ C d : ℝ}
    (hx0 : x 0 ∈ s) (hxδ : x δ ∈ s)
    (hfix0 : T 0 (x 0) = x 0) (hfixδ : T δ (x δ) = x δ)
    (hcontract : ∀ y ∈ s, ∀ z ∈ s, ‖T δ y - T δ z‖ ≤ (1 / 2) * ‖y - z‖)
    (hdiff : ∀ y ∈ s, ‖T δ y - T 0 y‖ ≤ C * d) :
    ‖x δ - x 0‖ ≤ 2 * C * d := by
  have h1 : ‖x δ - x 0‖ ≤ ‖T δ (x δ) - T δ (x 0)‖ + ‖T δ (x 0) - T 0 (x 0)‖ := by
    calc ‖x δ - x 0‖
        = ‖(T δ (x δ) - T δ (x 0)) + (T δ (x 0) - T 0 (x 0))‖ := by
          rw [hfixδ, hfix0, sub_add_sub_cancel]
      _ ≤ ‖T δ (x δ) - T δ (x 0)‖ + ‖T δ (x 0) - T 0 (x 0)‖ := norm_add_le _ _
  have h2 := hcontract (x δ) hxδ (x 0) hx0
  have h3 := hdiff (x 0) hx0
  linarith only [h1, h2, h3]

/-- Closed-ball Banach-space version of
`norm_fixedPoint_sub_le_of_half_contraction` for a family of self-maps `T δ` of
`closedBall c r`, each a `(1 / 2)`-contraction with
`‖T δ x - T 0 x‖ ≤ C * δ` on the ball. -/
theorem norm_fixedPoint_sub_le_closedBall_of_half_contraction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) (r : ℝ) (T : ℝ → E → E) (x : ℝ → E) {δ C : ℝ}
    (_hmaps : ∀ t, MapsTo (T t) (closedBall c r) (closedBall c r))
    (hx0 : x 0 ∈ closedBall c r) (hxδ : x δ ∈ closedBall c r)
    (hfix0 : T 0 (x 0) = x 0) (hfixδ : T δ (x δ) = x δ)
    (hcontract : ∀ t, ∀ y ∈ closedBall c r, ∀ z ∈ closedBall c r,
      ‖T t y - T t z‖ ≤ (1 / 2) * ‖y - z‖)
    (hdiff : ∀ y ∈ closedBall c r, ‖T δ y - T 0 y‖ ≤ C * δ) :
    ‖x δ - x 0‖ ≤ 2 * C * δ :=
  norm_fixedPoint_sub_le_of_half_contraction T x hx0 hxδ hfix0 hfixδ (hcontract δ) hdiff

/-- Localized low-norm version of `norm_fixedPoint_sub_le_of_half_contraction`
for a projection `forget` and a subadditive functional `N` on the low space. -/
theorem seedJoined_low_fixedPoint_sub_le_of_half_contraction {A E : Type*}
    [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set A} (forget : A →ₗ[ℝ] E) (N : E → ℝ)
    (hsub : ∀ x y, N (x + y) ≤ N x + N y)
    (step : ℝ → A → A) (u : ℝ → A) {δ C d : ℝ}
    (hu0 : u 0 ∈ s) (huδ : u δ ∈ s)
    (hfix0 : forget (step 0 (u 0)) = forget (u 0))
    (hfixδ : forget (step δ (u δ)) = forget (u δ))
    (hcontract : ∀ v ∈ s, ∀ w ∈ s,
      N (forget (step δ v) - forget (step δ w)) ≤ (1 / 2) * N (forget v - forget w))
    (hdiff : ∀ v ∈ s, N (forget (step δ v) - forget (step 0 v)) ≤ C * d) :
    N (forget (u δ) - forget (u 0)) ≤ 2 * C * d := by
  have heq : forget (u δ) - forget (u 0) =
      (forget (step δ (u δ)) - forget (step δ (u 0))) +
        (forget (step δ (u 0)) - forget (step 0 (u 0))) := by
    rw [hfixδ, hfix0, sub_add_sub_cancel]
  have h1 : N (forget (u δ) - forget (u 0)) ≤
      N (forget (step δ (u δ)) - forget (step δ (u 0))) +
        N (forget (step δ (u 0)) - forget (step 0 (u 0))) := by
    rw [heq]
    exact hsub _ _
  have h2 := hcontract (u δ) huδ (u 0) hu0
  have h3 := hdiff (u 0) hu0
  linarith only [h1, h2, h3]

end AbstractLipschitz

section JoinedLipschitz

variable {S I T B G Q : Type*} [Fintype S] {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)] [∀ j, CompleteSpace (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

/-- Parameter-difference bound for the joined seed iteration step: subtracting
the damped and undamped right-inverse equations cancels `A + D v` and `j g`,
leaving `δ • (j s - C v (R 0 v g))`. -/
theorem seedJoined_step_sub_zero_le
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (r : ℝ)
    (N : B → ℝ) (j : G →L[ℝ] Q) (A : Slots →ₗ[ℝ] Q) (D C : Slots → Slots →ₗ[ℝ] Q)
    (R : ℝ → Slots → G → Slots) (g s : G) {δmax low K₀ : ℝ}
    (hδmax : 0 < δmax) (hlow₀ : 0 ≤ low)
    (hsolve : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ f, (A + D v + δ • C v) (R δ v f) = j f)
    (hstep0 : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      R 0 v g ∈ seedJoinedTrialBall forget dirichlet tests weight r)
    (hlow : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ u, N (forget u) ≤ low * ‖(A + D v + δ • C v) u‖)
    (hCbound : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r, ‖C v w‖ ≤ K₀) :
    ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      N (forget (R δ v (g + δ • s)) - forget (R 0 v g)) ≤ low * (‖j s‖ + K₀) * |δ| := by
  intro δ hδ v hv
  have h0δ : |(0 : ℝ)| ≤ δmax := by simpa only [abs_zero] using hδmax.le
  have heq : (A + D v + δ • C v) (R δ v (g + δ • s) - R 0 v g) =
      δ • (j s - C v (R 0 v g)) := by
    rw [map_sub, hsolve δ hδ v hv (g + δ • s), map_add, map_smul]
    have hsplit : (A + D v + δ • C v) (R 0 v g) =
        (A + D v + (0 : ℝ) • C v) (R 0 v g) + δ • C v (R 0 v g) := by
      simp only [zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hsplit, hsolve 0 h0δ v hv g, smul_sub]
    abel
  have hb : ‖j s - C v (R 0 v g)‖ ≤ ‖j s‖ + K₀ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hCbound v hv (R 0 v g) (hstep0 v hv)))
  rw [← map_sub]
  calc N (forget (R δ v (g + δ • s) - R 0 v g))
      ≤ low * ‖(A + D v + δ • C v) (R δ v (g + δ • s) - R 0 v g)‖ := hlow δ hδ v hv _
    _ = low * (|δ| * ‖j s - C v (R 0 v g)‖) := by rw [heq, norm_smul, Real.norm_eq_abs]
    _ ≤ low * (|δ| * (‖j s‖ + K₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hlow₀
    _ = low * (‖j s‖ + K₀) * |δ| := by rw [← mul_assoc, mul_right_comm]

/-- **Lipschitz dependence of the joined seed fixed point** (Proposition 6.1, the limit `δ → 0`):
extending `exists_seedJoined_fixedPoint_of_chirp_slack` with subadditivity of `N` and a uniform
bound `K₀` on `C v w` over the trial ball yields a fixed-point family `u δ` for `|δ| ≤ δstar`
satisfying a Lipschitz bound in `|δ|` in both `N` and the ambient norm on the low slots. This feeds
`ball_lipschitz` in `SeedDampingFamily` (`GraphTrialSeedFamily.lean`). -/
theorem exists_seedJoined_fixedPoint_lipschitz_of_chirp_slack
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (hclosed : IsClosed (dirichlet : Set B)) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r)
    (N : B → ℝ) (M : ℝ) (hN : ∀ z, ‖z‖ ≤ N z) (hM : ∀ z, N z ≤ M * ‖z‖)
    (hsub : ∀ x y, N (x + y) ≤ N x + N y)
    (j : G →L[ℝ] Q) (A : Slots →ₗ[ℝ] Q) (D C : Slots → Slots →ₗ[ℝ] Q)
    (R : ℝ → Slots → G → Slots) (g s : G)
    {δmax high low base extra K₀ : ℝ} (hδmax : 0 < δmax) (hhigh₀ : 0 ≤ high) (hlow₀ : 0 ≤ low)
    (hsource : high * ‖g‖ ≤ r / 2) (hbase : low * base ≤ 1 / 4) :
    let ball := seedJoinedTrialBall forget dirichlet tests weight r
    let L := fun (δ : ℝ) (v : Slots) ↦ A + D v + δ • C v
    (∀ δ, |δ| ≤ δmax → ∀ v ∈ ball, ∀ f, L δ v (R δ v f) = j f) →
    (∀ δ, |δ| ≤ δmax → ∀ v ∈ ball, ∀ f,
      forget (R δ v f) ∈ dirichlet ∧ (∀ t, tests t (R δ v f) = 0) ∧
        ∀ i, seedJoinedCenterNorm weight i (R δ v f) ≤ high * ‖f‖) →
    (∀ δ, |δ| ≤ δmax → ∀ v ∈ ball, ∀ u, N (forget u) ≤ low * ‖L δ v u‖) →
    (∀ v ∈ ball, ∀ w ∈ ball, ∀ u ∈ ball,
      ‖(D w - D v) u‖ ≤ base * N (forget (v - w))) →
    (∀ v ∈ ball, ∀ w ∈ ball, ∀ u ∈ ball,
      ‖(C w - C v) u‖ ≤ extra * N (forget (v - w))) →
    (∀ v ∈ ball, ∀ w ∈ ball, ‖C v w‖ ≤ K₀) →
    Set.InjOn forget ball →
    ∃ δstar > 0, ∃ u : ℝ → Slots, ∀ δ, |δ| ≤ δstar →
      u δ ∈ ball ∧ R δ (u δ) (g + δ • s) = u δ ∧ L δ (u δ) (u δ) = j (g + δ • s) ∧
        N (forget (u δ) - forget (u 0)) ≤ (2 * (low * (‖j s‖ + K₀))) * |δ| ∧
        ‖forget (u δ) - forget (u 0)‖ ≤ (2 * (low * (‖j s‖ + K₀))) * |δ| := by
  intro ball L hsolve hhigh hlow hD hC hCbound hinj
  obtain ⟨δslack, hδslack, hslack⟩ := exists_seed_chirp_slack
    (high := high) (source := ‖s‖) (coeff := 0) (gain := low) (lip := extra) hr zero_lt_one
  let δstar := min δslack δmax
  have hδstar : 0 < δstar := lt_min hδslack hδmax
  let step : ℝ → Slots → Slots := fun δ v ↦ R δ v (g + δ • s)
  have hstep : ∀ δ, |δ| ≤ δstar → MapsTo (step δ) ball ball := by
    intro δ hδ v hv
    have hδ' := hδ.trans (min_le_right _ _)
    obtain ⟨hsrc, -, -⟩ := hslack δ (hδ.trans (min_le_left _ _))
    have hf : high * ‖g + δ • s‖ ≤ r := by
      have h := mul_le_mul_of_nonneg_left (norm_add_le g (δ • s)) hhigh₀
      rw [norm_smul, Real.norm_eq_abs, mul_add, mul_left_comm high] at h
      exact h.trans (by linarith only [hsource, hsrc])
    obtain ⟨hdir, ht, hn⟩ := hhigh δ hδ' v hv (g + δ • s)
    exact ⟨hdir, ht, fun i ↦ (hn i).trans hf⟩
  have hcontract : ∀ δ, |δ| ≤ δstar → ∀ v ∈ ball, ∀ w ∈ ball,
      N (forget (step δ v) - forget (step δ w)) ≤ (1 / 2) * N (forget v - forget w) := by
    intro δ hδ v hv w hw
    have hδ' := hδ.trans (min_le_right _ _)
    obtain ⟨-, -, hsmall⟩ := hslack δ (hδ.trans (min_le_left _ _))
    have heq : L δ v (step δ v - step δ w) =
        (D w - D v) (step δ w) + δ • (C w - C v) (step δ w) := by
      rw [map_sub, show L δ v (step δ v) = j (g + δ • s) from hsolve δ hδ' v hv _,
        ← show L δ w (step δ w) = j (g + δ • s) from hsolve δ hδ' w hw _]
      simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_sub, add_sub_add_left_eq_sub, add_sub_add_comm]
    let n := N (forget (v - w))
    have hn : 0 ≤ n := (norm_nonneg _).trans (hN _)
    have hb := hD v hv w hw (step δ w) (hstep δ hδ hw)
    have hc := hC v hv w hw (step δ w) (hstep δ hδ hw)
    have hlip : low * (base + |δ| * extra) ≤ 1 / 2 := by
      rw [mul_add, mul_left_comm low, mul_comm |δ|]
      linarith only [hbase, hsmall]
    rw [← map_sub, ← map_sub]
    calc N (forget (step δ v - step δ w))
        ≤ low * ‖L δ v (step δ v - step δ w)‖ := hlow δ hδ' v hv _
      _ ≤ low * ((base + |δ| * extra) * n) := by
        rw [heq, add_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb ?_)) hlow₀
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ ≤ (1 / 2) * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlip hn
  have hcomplete : IsComplete (forget '' ball) :=
    isComplete_image_seedJoinedTrialBall forget dirichlet hclosed tests weight ref href r
  have hzero : (0 : Slots) ∈ ball := zero_mem_seedJoinedTrialBall forget dirichlet tests weight hr.le
  have hex : ∀ δ, |δ| ≤ δstar → ∃ v ∈ ball, step δ v = v := by
    intro δ hδ
    obtain ⟨v, hv, -, -, hfix⟩ := exists_fixedPoint_low_of_half_contraction forget (step δ) 0
      hzero (hstep δ hδ) hcomplete N M hN hM (hcontract δ hδ)
    exact ⟨v, hv, hfix hinj⟩
  let u : ℝ → Slots := fun δ ↦ if h : |δ| ≤ δstar then (hex δ h).choose else 0
  have hu_spec : ∀ δ, |δ| ≤ δstar → u δ ∈ ball ∧ step δ (u δ) = u δ := by
    intro δ hδ
    dsimp only [u]
    rw [dite_eq_left hδ]
    exact (hex δ hδ).choose_spec
  have h0δ : |(0 : ℝ)| ≤ δstar := by simpa only [abs_zero] using hδstar.le
  have hstep0 : ∀ v ∈ ball, R 0 v g ∈ ball := by
    intro v hv
    simpa only [step, zero_smul, add_zero] using hstep 0 h0δ hv
  have hdiff := seedJoined_step_sub_zero_le forget dirichlet tests weight r N j A D C R g s
    hδmax hlow₀ hsolve hstep0 hlow hCbound
  refine ⟨δstar, hδstar, u, fun δ hδ ↦ ?_⟩
  obtain ⟨huδ, hfixδ⟩ := hu_spec δ hδ
  obtain ⟨hu0, hfix0⟩ := hu_spec 0 h0δ
  have hδ' := hδ.trans (min_le_right _ _)
  have hsol : L δ (u δ) (u δ) = j (g + δ • s) := by
    have hs := hsolve δ hδ' (u δ) huδ (g + δ • s)
    change L δ (u δ) (step δ (u δ)) = j (g + δ • s) at hs
    rwa [hfixδ] at hs
  have hNlip : N (forget (u δ) - forget (u 0)) ≤ (2 * (low * (‖j s‖ + K₀))) * |δ| :=
    seedJoined_low_fixedPoint_sub_le_of_half_contraction forget.toLinearMap N hsub step u hu0 huδ
      (congrArg forget hfix0) (congrArg forget hfixδ) (hcontract δ hδ)
      (fun v hv ↦ by
        change N (forget (R δ v (g + δ • s)) - forget (R 0 v (g + (0 : ℝ) • s))) ≤ _
        rw [zero_smul, add_zero]
        exact hdiff δ hδ' v hv)
  exact ⟨huδ, hfixδ, hsol, hNlip, (hN _).trans hNlip⟩

/-- **Lipschitz dependence for the Neumann right inverse** (Proposition 6.1, the limit `δ → 0`):
extending `exists_seedJoined_fixedPoint_of_frozen_inverse` with subadditivity of `N` and `0 ≤ M`
yields a fixed-point family `u δ` for `|δ| ≤ δstar` with explicit Lipschitz constant `2 * (2 * low₀
* (‖j s‖ + K₀))` where `K₀ = (‖Cc 0‖ + KC * (M * ‖forget‖ * r)) * r`. -/
theorem exists_seedJoined_fixedPoint_lipschitz_of_frozen_inverse
    [CompleteSpace Q]
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (hclosed : IsClosed (dirichlet : Set B)) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r)
    (N : B → ℝ) (M : ℝ) (hM₀ : 0 ≤ M) (hN : ∀ z, ‖z‖ ≤ N z) (hM : ∀ z, N z ≤ M * ‖z‖)
    (hsub : ∀ x y, N (x + y) ≤ N x + N y)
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
    let K₀ := (‖Cc 0‖ + KC * (M * ‖forget‖ * r)) * r
    ∃ δstar > 0, ∃ u : ℝ → Slots, ∀ δ, |δ| ≤ δstar →
      u δ ∈ seedJoinedTrialBall forget dirichlet tests weight r ∧
        seedJoinedNeumannInverse Gi j Dc Cc δ (u δ) (g + δ • s) = u δ ∧
        (A + (Dc (u δ) : Slots →ₗ[ℝ] Q) + δ • (Cc (u δ) : Slots →ₗ[ℝ] Q)) (u δ) =
          j (g + δ • s) ∧
        N (forget (u δ) - forget (u 0)) ≤ (2 * (2 * low₀ * (‖j s‖ + K₀))) * |δ| ∧
        ‖forget (u δ) - forget (u 0)‖ ≤ (2 * (2 * low₀ * (‖j s‖ + K₀))) * |δ| := by
  intro K₀
  have hzero : (0 : Slots) ∈ seedJoinedTrialBall forget dirichlet tests weight r :=
    zero_mem_seedJoinedTrialBall forget dirichlet tests weight hr.le
  have hCbound : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r,
        ‖((Cc v : Slots →ₗ[ℝ] Q) w)‖ ≤ K₀ := by
    intro v hv w hw
    have hvr : ‖v‖ ≤ r := (norm_le_seedJoinedCenterNorm_of_ref weight ref href v).trans (hv.2.2 ref)
    have hwr : ‖w‖ ≤ r := (norm_le_seedJoinedCenterNorm_of_ref weight ref href w).trans (hw.2.2 ref)
    have hfv : ‖forget (0 - v)‖ ≤ ‖forget‖ * r := by
      rw [zero_sub, map_neg, norm_neg]
      exact (forget.le_opNorm v).trans (mul_le_mul_of_nonneg_left hvr (norm_nonneg forget))
    have hNfv : N (forget (0 - v)) ≤ M * (‖forget‖ * r) :=
      (hM _).trans (mul_le_mul_of_nonneg_left hfv hM₀)
    have hdiff : ‖(Cc v - Cc 0) w‖ ≤ KC * (M * ‖forget‖ * r) * r := by
      calc ‖(Cc v - Cc 0) w‖
          ≤ KC * N (forget (0 - v)) * ‖w‖ := hClip 0 hzero v hv w
        _ ≤ KC * (M * (‖forget‖ * r)) * r :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNfv hKC) hwr (norm_nonneg w)
              (mul_nonneg hKC (mul_nonneg hM₀ (mul_nonneg (norm_nonneg forget) hr.le)))
        _ = KC * (M * ‖forget‖ * r) * r := by rw [← mul_assoc M]
    have h0w : ‖Cc 0 w‖ ≤ ‖Cc 0‖ * r :=
      ((Cc 0).le_opNorm w).trans (mul_le_mul_of_nonneg_left hwr (norm_nonneg (Cc 0)))
    calc ‖((Cc v : Slots →ₗ[ℝ] Q) w)‖
        = ‖(Cc v - Cc 0) w + Cc 0 w‖ := by
          change ‖Cc v w‖ = ‖(Cc v w - Cc 0 w) + Cc 0 w‖
          rw [sub_add_cancel]
      _ ≤ ‖(Cc v - Cc 0) w‖ + ‖Cc 0 w‖ := norm_add_le _ _
      _ ≤ KC * (M * ‖forget‖ * r) * r + ‖Cc 0‖ * r := add_le_add hdiff h0w
      _ = K₀ := by dsimp only [K₀]; rw [← add_mul, add_comm]
  have hhigh₀ : 0 ≤ g₀ * (2 * ‖j‖) := mul_nonneg hg₀ (mul_nonneg zero_le_two (norm_nonneg j))
  exact exists_seedJoined_fixedPoint_lipschitz_of_chirp_slack forget dirichlet hclosed tests weight
    ref href r hr N M hN hM hsub j A (fun v ↦ (Dc v : Slots →ₗ[ℝ] Q))
    (fun v ↦ (Cc v : Slots →ₗ[ℝ] Q)) (seedJoinedNeumannInverse Gi j Dc Cc) g s
    (extra := KC * r) (K₀ := K₀) hδmax hhigh₀ (mul_nonneg zero_le_two hlow₀) hsource hbase
    (seedJoinedNeumannInverse_solve forget dirichlet tests weight r j A Dc Cc Gi hAG hsmall)
    (seedJoinedNeumannInverse_high forget dirichlet tests weight r j Dc Cc Gi hg₀ hGdir hGtest
      hGhigh hsmall)
    (seedJoined_low_of_frozen forget dirichlet tests weight r N A _ _ hlow₀ hA
      (fun δ hδ v hv u ↦ hP δ hδ v hv u))
    (seedJoined_difference_of_lipschitz forget dirichlet tests weight ref href r N hN _ hKD
      (fun v hv w hw u ↦ hDlip v hv w hw u))
    (seedJoined_difference_of_lipschitz forget dirichlet tests weight ref href r N hN _ hKC
      (fun v hv w hw u ↦ hClip v hv w hw u))
    hCbound
    (seedJoined_injOn_of_ker forget dirichlet tests weight r hker)

end JoinedLipschitz

end NLW
