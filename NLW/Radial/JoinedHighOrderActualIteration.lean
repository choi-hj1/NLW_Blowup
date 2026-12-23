module

public import NLW.Radial.JoinedHighOrderCloseLimit
import NLW.Acoustic.GraphTrialSeedLipschitz
import NLW.Acoustic.SeedChirpEstimate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The iteration for the seed with the inverse at each trial field

Section 6.1, the contraction in the proof of Proposition 6.1. The equation is quasilinear, and the
inverse of the joined operator gains one derivative while the change of the principal tensor costs
two. The trial operators are therefore not bounded perturbations of a fixed inverse at high order.
As in the paper the inverse of Proposition 5.3 is applied to the operator at each trial field, with
bounds of order `m` uniform over the trial ball, and differences are estimated only at order zero.
The order-zero estimate is required only for derivative graphs with the Dirichlet condition.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

variable {S I T Lo Y Q : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

/-- Proposition 5.3 for the operators `op δ v` at the damping `δ` and the trial fields `v` of a
ball, in the form used in Section 6.1. The sources of order `m` form the space `Y`, and `κ` is their
embedding in the sources `Q` of order zero. All conditions on fields concern derivative graphs, that
is, tuples of slots on which the derivative tests vanish. -/
structure JoinedTrialInverse (forget : Slots →L[ℝ] Lo) (dirichlet : Submodule ℝ Lo)
    (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (radius : ℝ)
    (lowNorm : Lo → ℝ) (κ : Y →L[ℝ] Q) (op : ℝ → Slots → Slots →ₗ[ℝ] Q)
    (solve : ℝ → Slots → Y → Slots) (cap high low : ℝ) : Prop where
  /-- the equation -/
  equation : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ y, op δ v (solve δ v y) = κ y
  /-- the Dirichlet condition -/
  mem_dirichlet : ∀ δ, |δ| ≤ cap →
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ y,
      forget (solve δ v y) ∈ dirichlet
  /-- the solutions are derivative graphs -/
  test : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ y t, tests t (solve δ v y) = 0
  /-- (5.12) at order `m`, uniform over the trial ball -/
  high_le : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ i y, seedJoinedCenterNorm weight i (solve δ v y) ≤ high * ‖y‖
  /-- (5.12) at order zero, for derivative graphs -/
  low_le : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ u, forget u ∈ dirichlet → (∀ t, tests t u = 0) →
      lowNorm (forget u) ≤ low * ‖op δ v u‖

namespace JoinedTrialInverse

/-- The difference of two derivative graphs in the ball solving equations with
nearby operators. -/
theorem low_sub_le {forget : Slots →L[ℝ] Lo} {dirichlet : Submodule ℝ Lo}
    {tests : T → Slots →L[ℝ] ℝ}
    {weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)} {radius : ℝ}
    {lowNorm : Lo → ℝ} {κ : Y →L[ℝ] Q} {op : ℝ → Slots → Slots →ₗ[ℝ] Q}
    {solve : ℝ → Slots → Y → Slots} {cap high low : ℝ}
    (h : JoinedTrialInverse forget dirichlet tests weight radius lowNorm κ op
    solve cap high low) (hlow : 0 ≤ low) {δ : ℝ} (hδ : |δ| ≤ cap) {v u u' : Slots}
    (hv : v ∈ seedJoinedTrialBall forget dirichlet tests weight radius)
    (hu : u ∈ seedJoinedTrialBall forget dirichlet tests weight radius)
    (hu' : u' ∈ seedJoinedTrialBall forget dirichlet tests weight radius) {f : Q} {R : ℝ}
    (hf : op δ v u = f) (hR : ‖f - op δ v u'‖ ≤ R) :
    lowNorm (forget u - forget u') ≤ low * R := by
  rw [← map_sub]
  refine (h.low_le δ hδ v hv _ ?_ fun t => ?_).trans (mul_le_mul_of_nonneg_left ?_ hlow)
  · rw [map_sub]
    exact dirichlet.sub_mem hu.1 hu'.1
  · rw [map_sub, hu.2.1 t, hu'.2.1 t, sub_self]
  · rwa [map_sub, hf]

/-- Section 6.1, the contraction and the limit `δ → 0` in the proof of Proposition 6.1. The change
of the operator with the trial field is measured from the order-zero norm of the difference of the
trial fields to the order-zero norm of the source, on outputs in the high-order ball. For all small
`δ` there is exactly one solution in the ball, and it depends on `δ` in a Lipschitz way at order
zero. -/
theorem exists_fixedPoints [∀ i, CompleteSpace (E i)] [CompleteSpace Lo]
    {forget : Slots →L[ℝ] Lo} {dirichlet : Submodule ℝ Lo} {tests : T → Slots →L[ℝ] ℝ}
    {weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)} {radius : ℝ}
    {lowNorm : Lo → ℝ} {κ : Y →L[ℝ] Q} {op : ℝ → Slots → Slots →ₗ[ℝ] Q}
    {solve : ℝ → Slots → Y → Slots} {cap high low : ℝ}
    (h: JoinedTrialInverse forget dirichlet tests weight radius lowNorm κ op solve cap high low)
    (hclosed : IsClosed (dirichlet : Set Lo)) (ref : I)
    (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖) (hcap : 0 < cap)
    (hr : 0 < radius) (hhigh : 0 ≤ high) (hlow : 0 ≤ low) {comparison : ℝ}
    (hN : ∀ z, ‖z‖ ≤ lowNorm z) (hM : ∀ z, lowNorm z ≤ comparison * ‖z‖)
    (hsep : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) (source chirp : Y)
    (hsource : high * ‖source‖ ≤ radius / 2) {lip K : ℝ} (hlip : low * lip ≤ 1 / 2)
    (hop : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ u ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ‖(op δ w - op δ v) u‖ ≤ lip * lowNorm (forget v - forget w))
    (hdamping : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ u ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ‖(op 0 v - op δ v) u‖ ≤ K * |δ|) :
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧ ∃ u : ℝ → Slots, ∀ δ, |δ| ≤ cap' →
      u δ ∈ seedJoinedTrialBall forget dirichlet tests weight radius ∧
        op δ (u δ) (u δ) = κ (source + δ • chirp) ∧
        (∀ u' ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
          op δ u' u' = κ (source + δ • chirp) → u' = u δ) ∧
        lowNorm (forget (u δ) - forget (u 0)) ≤ 2 * (low * (‖κ chirp‖ + K)) * |δ| := by
  let TrialBall : Set Slots := seedJoinedTrialBall forget dirichlet tests weight radius
  set c := min cap (radius / (2 * (high * ‖chirp‖ + 1))) with hc
  have hden : 0 < high * ‖chirp‖ + 1 := by positivity
  have hc₀ : 0 < c := lt_min hcap (by positivity)
  have hcc : c ≤ cap := min_le_left _ _
  have hsrc (δ : ℝ) (hδ : |δ| ≤ c) : high * ‖source + δ • chirp‖ ≤ radius := by
    have h₁ : |δ| * (2 * (high * ‖chirp‖ + 1)) ≤ radius :=
      (le_div_iff₀ (by positivity)).1 (hδ.trans (min_le_right _ _))
    have h₂ := mul_le_mul_of_nonneg_left (norm_add_le source (δ • chirp)) hhigh
    rw [norm_smul, Real.norm_eq_abs, mul_add] at h₂
    have h₃ : high * (|δ| * ‖chirp‖) = |δ| * (high * ‖chirp‖) := mul_left_comm _ _ _
    have h₄ := abs_nonneg δ
    linarith
  let step : ℝ → Slots → Slots := fun δ v => solve δ v (source + δ • chirp)
  have hstep (δ : ℝ) (hδ : |δ| ≤ c) : MapsTo (step δ) TrialBall TrialBall := fun v hv =>
    ⟨h.mem_dirichlet δ (hδ.trans hcc) v hv _, h.test δ (hδ.trans hcc) v hv _,
      fun i => (h.high_le δ (hδ.trans hcc) v hv i _).trans (hsrc δ hδ)⟩
  have hNn (z : Lo) : 0 ≤ lowNorm z := (norm_nonneg z).trans (hN z)
  -- the contraction, for any two solutions with trial fields in the ball
  have hdiff (δ : ℝ) (hδ : |δ| ≤ c) {v w u u' : Slots} (hv : v ∈ TrialBall) (hw : w ∈ TrialBall)
      (hu : u ∈ TrialBall) (hu' : u' ∈ TrialBall) (he : op δ v u = κ (source + δ • chirp))
      (he' : op δ w u' = κ (source + δ • chirp)) :
      lowNorm (forget u - forget u') ≤ 1 / 2 * lowNorm (forget v - forget w) := by
    have h₁ : κ (source + δ • chirp) - op δ v u' = (op δ w - op δ v) u' := by
      rw [LinearMap.sub_apply, he']
    have h₂ := h.low_sub_le hlow (hδ.trans hcc) hv hu hu' he
      (h₁ ▸ hop δ (hδ.trans hcc) v hv w hw u' hu' :
        ‖κ (source + δ • chirp) - op δ v u'‖ ≤ lip * lowNorm (forget v - forget w))
    rw [← mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hlip (hNn _))
  have hcontract (δ : ℝ) (hδ : |δ| ≤ c) : ∀ v ∈ TrialBall, ∀ w ∈ TrialBall,
      lowNorm (forget (step δ v) - forget (step δ w)) ≤
        1 / 2 * lowNorm (forget v - forget w) := fun v hv w hw =>
    hdiff δ hδ hv hw (hstep δ hδ hv) (hstep δ hδ hw) (h.equation δ (hδ.trans hcc) v hv _)
      (h.equation δ (hδ.trans hcc) w hw _)
  have hcomplete : IsComplete (forget '' TrialBall) :=
    isComplete_image_seedJoinedTrialBall forget dirichlet hclosed tests weight ref href radius
  have hzero : (0 : Slots) ∈ TrialBall :=
    zero_mem_seedJoinedTrialBall forget dirichlet tests weight hr.le
  have hinj : Set.InjOn forget TrialBall :=
    seedJoined_injOn_of_ker forget dirichlet tests weight radius hsep
  have hex (δ : ℝ) (hδ : |δ| ≤ c) : ∃ v ∈ TrialBall, step δ v = v := by
    obtain ⟨v, hv, -, -, hfix⟩ := exists_fixedPoint_low_of_half_contraction forget (step δ) 0
      hzero (hstep δ hδ) hcomplete lowNorm comparison hN hM (hcontract δ hδ)
    exact ⟨v, hv, hfix hinj⟩
  let u : ℝ → Slots := fun δ => if hδ : |δ| ≤ c then (hex δ hδ).choose else 0
  have hu (δ : ℝ) (hδ : |δ| ≤ c) : u δ ∈ TrialBall ∧ step δ (u δ) = u δ := by
    dsimp only [u]
    rw [dite_eq_left hδ]
    exact (hex δ hδ).choose_spec
  have heq (δ : ℝ) (hδ : |δ| ≤ c) : op δ (u δ) (u δ) = κ (source + δ • chirp) := by
    have h₁ : op δ (u δ) (step δ (u δ)) = κ (source + δ • chirp) :=
      h.equation δ (hδ.trans hcc) (u δ) (hu δ hδ).1 _
    rwa [(hu δ hδ).2] at h₁
  have h0 : |(0 : ℝ)| ≤ c := by rw [abs_zero]; exact hc₀.le
  refine ⟨c, hc₀, hcc, u, fun δ hδ => ⟨(hu δ hδ).1, heq δ hδ, fun u' hu' he' => ?_, ?_⟩⟩
  · have h₁ := hdiff δ hδ hu' (hu δ hδ).1 hu' (hu δ hδ).1 he' (heq δ hδ)
    have h₂ := hNn (forget u' - forget (u δ))
    have h₃ : ‖forget u' - forget (u δ)‖ ≤ 0 := (hN _).trans (by linarith)
    exact hinj hu' (hu δ hδ).1 (sub_eq_zero.1 (norm_le_zero_iff.1 h₃))
  · have hδ' := hδ.trans hcc
    have hu₀ := (hu 0 h0).1
    have he₀ : op 0 (u 0) (u 0) = κ source := by
      have h₁ := heq 0 h0
      rwa [zero_smul, add_zero] at h₁
    have h₁ : κ (source + δ • chirp) - op δ (u δ) (u 0) =
        (op δ (u 0) - op δ (u δ)) (u 0) + (δ • κ chirp + (op 0 (u 0) - op δ (u 0)) (u 0)) := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, he₀, map_add, map_smul]
      abel
    have h₂ := h.low_sub_le hlow hδ' (hu δ hδ).1 (hu δ hδ).1 hu₀ (heq δ hδ)
      (R := lip * lowNorm (forget (u δ) - forget (u 0)) + (|δ| * ‖κ chirp‖ + K * |δ|)) (by
        rw [h₁]
        refine (norm_add_le _ _).trans (add_le_add (hop δ hδ' _ (hu δ hδ).1 _ hu₀ _ hu₀) ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ (hdamping δ hδ' _ hu₀ _ hu₀))
        rw [norm_smul, Real.norm_eq_abs])
    have h₃ := mul_le_mul_of_nonneg_right hlip (hNn (forget (u δ) - forget (u 0)))
    have h₄ : low * (lip * lowNorm (forget (u δ) - forget (u 0)) + (|δ| * ‖κ chirp‖ + K * |δ|)) =
        low * lip * lowNorm (forget (u δ) - forget (u 0)) +
          low * (‖κ chirp‖ + K) * |δ| := by ring
    rw [h₄] at h₂
    linarith

end JoinedTrialInverse

/-- Section 5.6 (removal of the regularization), for the operators of Section 6.1. For each damping
and trial field let `Uτ δ v i` be the regularized solution operators at order zero, with weak limit
`U δ v`, and suppose that the estimate of order `m` holds for a dense set of smooth sources with
constants independent of the regularization, the weight, the damping and the trial field. If the
limits solve the equation and the order-zero estimate holds for derivative graphs, then
`JoinedTrialInverse` holds with the high-order constant `card S * C₁`. -/
theorem exists_joinedTrialInverse_of_regularized [∀ i, CompleteSpace (E i)]
    {Lo : Type*} [NormedAddCommGroup Lo] [InnerProductSpace ℝ Lo] [CompleteSpace Lo]
    {ι F : Type*} {l : Filter ι} [l.NeBot] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (forget : Slots →L[ℝ] Lo) (dirichlet : Submodule ℝ Lo) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (radius : ℝ)
    (lowNorm : Lo → ℝ) (hsep : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0)
    (j₀ : Y →L[ℝ] F) (κ : Y →L[ℝ] Q) (op : ℝ → Slots → Slots →ₗ[ℝ] Q) {cap low C C₁ : ℝ}
    (Uτ : ℝ → Slots → ι → F →L[ℝ] Lo) (U : ℝ → Slots → F →L[ℝ] Lo) {D : Set Y} (hD : Dense D)
    (hU : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ f,
      Tendsto (fun i => toWeakSpace ℝ Lo (Uτ δ v i f)) l (𝓝 (toWeakSpace ℝ Lo (U δ v f))))
    (hUd : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ f, U δ v f ∈ dirichlet)
    (hreg : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ y ∈ D, ∀ᶠ i in l, ∃ w : Slots, (∀ t, tests t w = 0) ∧ forget w = Uτ δ v i (j₀ y) ∧
        ‖w‖ ≤ C * ‖y‖ ∧ ∀ i j, ‖weight i j (w j)‖ ≤ C₁ * ‖y‖)
    (hequation : ∀ δ, |δ| ≤ cap →
      ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ y u,
        (∀ t, tests t u = 0) → forget u = U δ v (j₀ y) → op δ v u = κ y)
    (hlow : ∀ δ, |δ| ≤ cap → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ u, forget u ∈ dirichlet → (∀ t, tests t u = 0) →
        lowNorm (forget u) ≤ low * ‖op δ v u‖) :
    ∃ solve : ℝ → Slots → Y → Slots, JoinedTrialInverse forget dirichlet tests weight radius
      lowNorm κ op solve cap (Fintype.card S * C₁) low := by
  have hinv (δ : ℝ) (v : Slots) : ∃ inverse : Y → Slots, |δ| ≤ cap →
      v ∈ seedJoinedTrialBall forget dirichlet tests weight radius →
      (∀ y t, tests t (inverse y) = 0) ∧ (∀ y, forget (inverse y) = U δ v (j₀ y)) ∧
        ∀ i y, seedJoinedCenterNorm weight i (inverse y) ≤ Fintype.card S * C₁ * ‖y‖ := by
    by_cases hc : |δ| ≤ cap ∧ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius
    · obtain ⟨inverse, h₁, h₂, h₃⟩ := exists_seedJoined_inverse_high_of_regularized (l := l) forget
        tests weight hsep j₀ (Uτ δ v) (U δ v) (hU δ hc.1 v hc.2) hD (hreg δ hc.1 v hc.2)
      exact ⟨inverse, fun _ _ => ⟨h₁, h₂, h₃⟩⟩
    · exact ⟨0, fun hδ hv => absurd ⟨hδ, hv⟩ hc⟩
  choose solve hsolve using hinv
  exact ⟨solve,
    { equation := fun δ hδ v hv y => hequation δ hδ v hv y _ ((hsolve δ v hδ hv).1 y)
        ((hsolve δ v hδ hv).2.1 y)
      mem_dirichlet := fun δ hδ v hv y => by
        rw [(hsolve δ v hδ hv).2.1 y]
        exact hUd δ hδ v hv _
      test := fun δ hδ v hv => (hsolve δ v hδ hv).1
      high_le := fun δ hδ v hv => (hsolve δ v hδ hv).2.2
      low_le := hlow }⟩

end NLW
