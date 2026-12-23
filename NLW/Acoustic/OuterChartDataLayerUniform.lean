module

public import NLW.Acoustic.OuterChartDataLayerExact
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact outgoing solutions which start from a transition layer

Section 4.2, (4.10) and Section 4.4, Proposition 4.6. This file states what an exact outgoing
solution from a given transition layer is, with one constant for the profile and for the control of
the differences, and when a layer has such solutions on all disks of a family of charts. It also
contains the argument by which a constant can be chosen before the layer: layers with worse and
worse constants could be put into one sequence. The existence of the solutions is not proved here.
In this file `H_*` is the function `B₁` of Lemma 3.10. The function `R̂₀` is that of (4.11).
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- Let a property with a constant `K` be given for data `d` with index `n`, which is weaker for larger
`K`. If for every sequence of data there is a constant for all large `n`, then there is one constant for
all data with large `n`. -/
theorem exists_outerChart_uniform_of_sequences {D : ℕ → Type*} (hne : ∀ n, Nonempty (D n))
    {Φ : ℕ → ∀ n, D n → Prop} (hmono : ∀ {K K' n} {d : D n}, K ≤ K' → Φ K n d → Φ K' n d)
    (h : ∀ d : ∀ n, D n, ∃ K, ∀ n, K ≤ n → Φ K n (d n)) : ∃ K, ∀ n, K ≤ n → ∀ d, Φ K n d := by
  classical
  by_contra! hbad
  -- For each index the data which are bad for the largest possible constant.
  let P (n K : ℕ) : Prop := ∃ d : D n, ¬Φ K n d
  let m (n : ℕ) : ℕ := Nat.findGreatest (P n) n
  have hd (n : ℕ) : ∃ d : D n, P n (m n) → ¬Φ (m n) n d := by
    by_cases hP : P n (m n)
    · obtain ⟨d, hd⟩ := hP
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨(hne n).some, fun h ↦ absurd h hP⟩
  choose d hd using hd
  obtain ⟨K, hK⟩ := h d
  obtain ⟨n, hn, e, he⟩ := hbad K
  have h₁ : P n K := ⟨e, he⟩
  exact hd n (Nat.findGreatest_spec (P := P n) hn h₁)
    (hmono (Nat.le_findGreatest hn h₁) (hK n hn))

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}

namespace OuterChartLayer

variable {J n : ℕ} (D : OuterChartLayer T J n)

/-- A layer with a residual of higher order as a layer with a residual of lower order. -/
@[expose] def lower {J' : ℕ} (hJ : J' ≤ J) : OuterChartLayer T J' n :=
  { D with
    residual := by
      obtain ⟨G, hG, h⟩ := D.residual
      refine ⟨_, (SeedTaperAtlas.Good.eps_pow _ (J - J')).mul hG, fun k q hq ↦ ?_⟩
      rw [h k q hq, ← mul_assoc]
      change _ = S.eps (S.base k.1) ^ J' * S.eps (S.base k.1) ^ (J - J') * G k q
      rw [← pow_add, Nat.add_sub_cancel' hJ] }

/-- The graphs `(κ - 1) / ε²` of a layer as functions of `r`, the chart position and the angles. -/
@[expose] noncomputable def graph (k : K) (q : OuterChartPoint) : ℝ :=
  outerChartSeedAt S D.ε₀ (T.rise D.ε₀) k q

/-- The potential `G^in + ε⁴ h` of a layer on its graphs. -/
@[expose] noncomputable def potential (k : K) (q : OuterChartPoint) : ℝ :=
  T.inward k ((1 + outerChartScale S k * (outerChartScale S k * D.graph k q), q.2.1), q.2.2) +
    outerChartScale S k ^ 4 *
      outerChartSeedAt S D.ε₀ (fun k q ↦ D.small.coeff.root k q * D.small.coeff.pot D.w k q) k q

/-- The velocity `R^in - ε² R̂₀ (1 + ε w)` of a layer on its graphs. -/
@[expose] noncomputable def velocity (k : K) (q : OuterChartPoint) : ℝ :=
  1 + outerChartScale S k * T.wave k
      (outerChartLiftPoint ((outerChartScale S k * D.graph k q, q.2) : OutgoingJetPoint)) -
    outerChartScale S k ^ 2 * (layerRoot (outerChartSeedDensity T k q.2.1) q.1 + outerChartScale S k *
      outerChartSeedAt S D.ε₀ (fun k q ↦ D.small.coeff.root k q * D.w k q) k q)

end OuterChartLayer

/-- One normalized outgoing profile whose derivatives in `e ∂ₛ` and the chart letters are at most `B` for
`a < s < 13 / 8`, through the orders which `OuterProfileBounds` requires for `n` derivatives of the
coefficients. The profile is smooth and periodic and its velocity is at least `3 / 4`, and at most `5 / 4` for
these `s`. -/
structure OuterChartProfileLE (n : ℕ) (B e a : ℝ) (O : OuterProfile) (F : OuterFrame) : Prop where
  smooth : O.Smooth
  periodic : O.Periodic
  Q : ∀ u : List (Option BootLetter), u.length ≤ n + 3 → ∀ z ∈ outerChartGraphRegion a,
    |outerChartWord (outerScaledLetter e) u O.Q z| ≤ B
  r : ∀ u : List (Option BootLetter), u.length ≤ n + 1 → ∀ z ∈ outerChartGraphRegion a,
    |outerChartWord (outerScaledLetter e) u O.r z| ≤ B
  rest : ∀ u : List (Option BootLetter), u.length ≤ n → ∀ z ∈ outerChartGraphRegion a,
    |outerChartWord (outerScaledLetter e) u O.e z| ≤ B
  frame : ∀ i, |outerCoeff F.D i| ≤ B ∧ ∀ v, |outerCoeff (F.Y e v) i| ≤ B
  speed_ge : ∀ z, 3 / 4 ≤ O.speed F e z
  speed_le : ∀ z ∈ outerChartGraphRegion a, O.speed F e z ≤ 5 / 4

/-- A family of profiles with one constant satisfies `OuterProfileBounds`. -/
theorem OuterChartProfileLE.bounds {P : Type*} {n : ℕ} {B : ℝ} {ε a : P → ℝ} {O : P → OuterProfile}
    {F : P → OuterFrame} (h : ∀ i, OuterChartProfileLE n B (ε i) (a i) (O i) (F i))
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    OuterProfileBounds n ε (fun i ↦ outerChartGraphRegion (a i)) O F where
  small := hε
  Q := ⟨fun i ↦ (h i).smooth.Q, B, fun u hu i z hz ↦ (h i).Q u hu z hz⟩
  r := ⟨fun i ↦ (h i).smooth.r, B, fun u hu i z hz ↦ (h i).r u hu z hz⟩
  e := ⟨fun i ↦ (h i).smooth.e, B, fun u hu i z hz ↦ (h i).rest u hu z hz⟩
  frame := ⟨B, fun i ↦ (h i).frame⟩
  ne_zero i z := ((by norm_num : (0 : ℝ) < 3 / 4).trans_le ((h i).speed_ge z)).ne'
  speed i z hz := ⟨(h i).speed_ge z, ((h i).speed_le z hz).trans (by norm_num)⟩

theorem OuterChartProfileLE.mono {n : ℕ} {B B' e a : ℝ} {O : OuterProfile} {F : OuterFrame}
    (h : OuterChartProfileLE n B e a O F) (hB : B ≤ B') : OuterChartProfileLE n B' e a O F where
  smooth := h.smooth
  periodic := h.periodic
  Q u hu z hz := (h.Q u hu z hz).trans hB
  r u hu z hz := (h.r u hu z hz).trans hB
  rest u hu z hz := (h.rest u hu z hz).trans hB
  frame i := ⟨(h.frame i).1.trans hB, fun v ↦ ((h.frame i).2 v).trans hB⟩
  speed_ge := h.speed_ge
  speed_le := h.speed_le

/-- The actual outgoing profiles of a family with the clamp `χ` have one constant for small `ε`. -/
theorem OuterChartActualProfile.exists_profileLE {P : Type*} {ε a : P → ℝ} {I : P → OuterChartInput}
    {g : P → OuterChartShift} {N Λ : ℕ} {χ : ℝ → ℝ} {ε₂ : ℝ}
    (h : OuterChartActualProfile N Λ ε a I g χ ε₂) (n : ℕ) : ∃ B : ℝ, ∀ i, ε i ≤ ε₂ →
      OuterChartProfileLE n B (ε i) (a i) (outerChartActual N Λ (ε i) (I i) (g i) χ)
        (outerChartActualFrame N Λ) := by
  have hb := h.bounds n
  obtain ⟨B₁, h₁⟩ := hb.Q.2
  obtain ⟨B₂, h₂⟩ := hb.r.2
  obtain ⟨B₃, h₃⟩ := hb.e.2
  obtain ⟨B₄, h₄⟩ := hb.frame
  let B := |B₁| + |B₂| + |B₃| + |B₄|
  have hB₁ : B₁ ≤ B := by
    linarith [le_abs_self B₁, abs_nonneg B₂, abs_nonneg B₃, abs_nonneg B₄]
  have hB₂ : B₂ ≤ B := by
    linarith [le_abs_self B₂, abs_nonneg B₁, abs_nonneg B₃, abs_nonneg B₄]
  have hB₃ : B₃ ≤ B := by
    linarith [le_abs_self B₃, abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₄]
  have hB₄ : B₄ ≤ B := by
    linarith [le_abs_self B₄, abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₃]
  refine ⟨B, fun i hi ↦ ?_⟩
  let i' : {i // ε i ≤ ε₂} := ⟨i, hi⟩
  exact
    { smooth := hb.smooth i'
      periodic := ⟨(h.slow n).Q i', (h.slow n).r i', (h.slow n).e i'⟩
      Q := fun u hu z hz ↦ (h₁ u hu i' z hz).trans hB₁
      r := fun u hu z hz ↦ (h₂ u hu i' z hz).trans hB₂
      rest := fun u hu z hz ↦ (h₃ u hu i' z hz).trans hB₃
      frame := fun l ↦ ⟨(h₄ i' l).1.trans hB₄, fun v ↦ ((h₄ i' l).2 v).trans hB₄⟩
      speed_ge := h.speed i hi
      speed_le := fun z hz ↦ by
        obtain ⟨-, h₁, h₂, -⟩ := h.graph i hi z hz _ rfl
        rw [h₂]
        exact h₁.2 }

/-- An exact outgoing solution on a chart `k` which starts from the transition layer `D`, over shrinking
disks of initial radius `ρ` about `o` with the reach constant `C`, for `s₀ ≤ s ≤ 3 / 2` with `s₀ = ε² R₀`:

* the profile `O` has the constant `B` through the order `m`, for `ε² < s < 13 / 8`, and its velocity is
  the one of the outgoing potential `Gout` on the graphs;
* the graphs `κ = 1 - s + ε² O.Q` are those of the outgoing primitive, the constant `c₀` and the
  correction `H_*` of `T`, for `ε² ≤ s ≤ 13 / 8` and chart positions in the disk of radius `b`;
* `G` is an exact flat solution near these graphs, and `w` is the difference of its velocity to the one
  of the outgoing potential `Gout`;
* on `s = s₀` the potential and the velocity of `G` are those of the layer;
* `|w| ≤ 1 / 4`, and `IsOutControl` of index `m` holds with the constant `Q`: the energy bounds
  (4.26) through the order `m`, and the pointwise bounds (4.23) for words with at most `m - 4`
  letters. -/
structure OuterChartLayerSolution (N Λ : ℕ) (lam : K → ℝ × ℝ → ℝ) (ℓ : ℝ) (m : ℕ) {J n : ℕ}
    (D : OuterChartLayer T J n) (k : K) (b B C Q ρ : ℝ) (o : ℝ × ℝ) (O : OuterProfile)
    (Gout G : OuterChartPoint → ℝ) (w₀ g₀ : InwardTraceParameters → ℝ) (W : Set OuterChartPoint)
    (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) : Prop where
  profile : OuterChartProfileLE m B (outerChartScale S k) (outerChartScale S k ^ 2) O
    (outerChartActualFrame N Λ)
  outgoing : ∀ z ∈ outerChartGraphRegion (outerChartScale S k ^ 2),
    OuterProfile.radialVelocity Gout (O.graphPoint (outerChartScale S k) z) =
      O.speed (outerChartActualFrame N Λ) (outerChartScale S k) z
  height : ∀ q : OuterChartPoint, q.1 ∈ Icc (outerChartScale S k ^ 2) (13 / 8) →
    q.2.1 ∈ outerChartDisk b → O.Q q = (outerPrimitive (10 * N) (outerChartScale S k)
      (outerChartFlatSource N Λ (lam k) (outerChartScale S k)) q + T.shift) +
        outerChartScale S k * outerChartSeedCorrection T k q.2
  exact : IsExactOutgoing O (outerChartActualFrame N Λ) (outerChartScale S k)
    (outerChartScale S k ^ 2 * ℓ) C (outerChartStart n) o ρ (outerChartScale S k ^ 2) (13 / 8) (3 / 2)
      Gout w₀ g₀ G W w p
  potential : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < ρ →
    G (O.graphPoint (outerChartScale S k) (outerChartScale S k ^ 2 * outerChartStart n, Y)) =
      D.potential k (outerChartStart n, Y)
  velocity : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < ρ → OuterProfile.radialVelocity G
    (O.graphPoint (outerChartScale S k) (outerChartScale S k ^ 2 * outerChartStart n, Y)) =
      D.velocity k (outerChartStart n, Y)
  small : ∀ t ∈ Icc (outerChartScale S k ^ 2 * outerChartStart n) (3 / 2),
    ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C (outerChartScale S k) (outerChartStart n) ρ o t →
      |w (t, Y)| ≤ 1 / 4
  control : ∀ t ∈ Icc (outerChartScale S k ^ 2 * outerChartStart n) (3 / 2),
    (O.jetSystem (outerChartActualFrame N Λ) (outerChartScale S k) (10 * N) w p).IsOutControl Q
      (outerChartScale S k) C (outerChartStart n) ρ o m t

/-- The bounds of a chart system are weaker for a larger constant. -/
theorem ChartSystem.IsOutControl.outerChart_mono {S : ChartSystem} {Q Q' ε C R₀ r t : ℝ} {o : ℝ × ℝ}
    {j : ℕ} (h : S.IsOutControl Q ε C R₀ r o j t) (hQ : Q ≤ Q') (hε : 0 ≤ ε) (hR : 0 ≤ R₀) :
    S.IsOutControl Q' ε C R₀ r o j t := by
  have hcap : 0 ≤ outgoingBootstrapCap j ε R₀ t :=
    mul_nonneg (Real.rpow_nonneg hR _) (by rw [pow_mul]; positivity)
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 x hx
  have hst := Real.sqrt_nonneg t
  have hle {X : ℝ} (hX : 0 ≤ X) : Q * X ≤ Q' * X := mul_le_mul_of_nonneg_right hQ hX
  exact ⟨h₁, fun z hz hz' ↦ ⟨((h₂ z hz hz').1).trans (hle (by positivity)),
      fun v ↦ ((h₂ z hz hz').2 v).trans (hle (by positivity))⟩,
    fun z hz hz' ↦ ⟨((h₃ z hz hz').1).trans (hle (by positivity)),
      fun v ↦ ((h₃ z hz hz').2 v).trans (hle (by positivity))⟩,
    h₄.trans (hle (Real.rpow_nonneg hR _))⟩

/-- For the transition layer `D` there are exact outgoing solutions with the bound `B` for the constants,
on the charts `j i`, which are disks of radius `r i`: there is a reach constant `C` between `4` and `B` such
that for all charts with `ε` below a number depending on `D`, and all disks of radius `ρ ≥ 5 + 4 C` about
`o` inside the disk of radius `r i / 2`, there is an `OuterChartLayerSolution` of initial radius `ρ - 2`
whose profile has the constant `B`, with a constant `Q` between `0` and `B`. -/
@[expose] def OuterChartLayerMatched (N Λ : ℕ) (lam : K → ℝ × ℝ → ℝ) (j : P → K) (r : P → ℝ) (ℓ : ℝ)
    (m : ℕ) (B : ℝ) {J n : ℕ} (D : OuterChartLayer T J n) : Prop :=
  ∃ C, 4 ≤ C ∧ C ≤ B ∧ ∃ ε₁ > (0 : ℝ), ∀ i, outerChartScale S (j i) ≤ ε₁ →
    ∀ {ρ : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ ρ →
      (∀ y, bootRadius o y < ρ → y ∈ outerChartInner (1 / 2) r i) →
        ∃ Q, 0 ≤ Q ∧ Q ≤ B ∧ ∃ O Gout G w₀ g₀ W w p, OuterChartLayerSolution N Λ lam ℓ m D (j i)
          (3 / 4 * r i) B C Q (ρ - 2) o O Gout G w₀ g₀ W w p

theorem OuterChartLayerMatched.mono {lam : K → ℝ × ℝ → ℝ} {j : P → K} {r : P → ℝ} {ℓ B B' : ℝ} {m J n : ℕ}
    {D : OuterChartLayer T J n} (h : OuterChartLayerMatched N Λ lam j r ℓ m B D) (hB : B ≤ B') :
    OuterChartLayerMatched N Λ lam j r ℓ m B' D := by
  obtain ⟨C, hC, hCB, ε₁, hε₁, h⟩ := h
  refine ⟨C, hC, hCB.trans hB, ε₁, hε₁, fun i hi ρ o hρ hy ↦ ?_⟩
  obtain ⟨Q, hQ, hQB, O, Gout, G, w₀, g₀, W, w, p, hsol⟩ := h i hi hρ hy
  exact ⟨Q, hQ, hQB.trans hB, O, Gout, G, w₀, g₀, W, w, p, { hsol with profile := hsol.profile.mono hB }⟩

end NLW
