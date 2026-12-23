module

public import NLW.Acoustic.OuterExactTransition
public import NLW.Acoustic.OuterExactSlab
public import NLW.Acoustic.OuterExactCaps
public import NLW.Acoustic.OuterExactRegular
import all NLW.Acoustic.OuterExactSmall
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.FinitePhysicalTensorSolution

/-! # The exact solution on the whole sphere

Section 6.3, the layer and the region beyond `s₀`, for the actual undamped physical system. The
comparison enters through the structure `OuterExactComparison`.

The single global reference premise: one height function and one reference potential, both smooth
and periodic on the whole domain of `(κ, θ, y)`, whose coefficient, tube and normal symbol bounds
hold in every cap of a finite net over the whole sphere. In the paper the comparison is Proposition
4.3 in the transition and the outgoing and slow solutions afterwards, and Section 6.3 gives the
latter as separate references on moving scaled disks. Gluing those local references into one global
reference is not done here; it is assumed.

The transition starts on a tilted graph `r = a`, for any `a` in `[-M₁ log (1 / ε), R₀)`, and ends
at `r = R₀`. In the application `a` is to be taken inside the region of exactness of the interior
solution; the theorem does not assume this. The
outgoing interval starts at `s = ε² R₀`. The data have finite regularity. The
result is in each case, under the premise above, a solution on the sphere, close
to the comparison, with the gradient constraint, and with time matrix bounded
below by the margin of the tube.
-/

public section

open Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "L'" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Jet" => AcousticJet
local notation "Phys" => AcousticPhysicalSectionPoint

local instance instCompactSpaceUnitSphereOuterExactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A finite `1 / 16`-net of poles with smooth retractions of the sphere to
the caps of radius `1 / 2`, which are the identity on the caps of radius
`1 / 4`. This is fixed geometry, independent of all parameters. -/
structure OuterExactNet {n : ℕ} (pole : Fin n → UnitSphere) (ρ : Fin n → Space → UnitSphere) :
    Prop where
  net : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) (1 / 16)
  smooth : ∀ i, ContDiff ℝ ∞ (fun y ↦ (ρ i y : Space))
  mem : ∀ i y, (ρ i y : Space) ∈ acousticSphericalCap (pole i) (1 / 2)
  eq_self : ∀ i (y : UnitSphere), (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) → ρ i y = y

/-- Section 6.3, the premise on the comparison on the graphs of the evolution interval `[a, b]`: one
section height `height` and one comparison potential `reference`, functions of `(κ, θ, y)` on the
whole domain, not one for each cap. The bounds are stated cap by cap for these two functions.

* `bounds`: the coefficient bounds of `OuterExactReference` in each cap, with
  constant `C`, lower bound `m₀` of the time matrix, word weights `lam`, `tau`,
  weight `w` of the potential, residual at most `σ`, and polynomial bounds
  `(ε ^ p)⁻¹` for the remaining quantities;
* `tube`: nondegeneracy and time matrix at least `c` for differences at most
  `ε ^ p`, on the closed interval;
* `principal`: the bounds of the normal symbol in each cap, with a constant
  `s₀ / 3` below the velocity coefficient. -/
structure OuterExactComparison (mode : FiniteGraphNormalization) (M : ℕ) (C : ℝ) (m₀ : ℝ → ℝ)
    (lam tau w : ℝ) (p : ℕ) (σ ε α L J : ℝ) (Ω : Angles) (height reference : Phys → ℝ)
    (a b c s₀ Ctr : ℝ) {n : ℕ} (pole : Fin n → UnitSphere) (ρ : Fin n → Space → UnitSphere) :
    Prop where
  height_smooth : ContDiff ℝ ∞ height
  height_periodic : AcousticPhysicalPeriodic height
  height_rate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0
  reference_smooth : ContDiff ℝ ∞ reference
  reference_periodic : AcousticPhysicalPeriodic reference
  bounds : ∀ i (B : ℝ → C(X, FiniteAcousticBackground)),
    (∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactCapBackground mode ε J Ω height reference (pole i) (ρ i) (t, (θ, y))) →
    ∃ (bg : Jet FiniteAcousticBackground) (A₀ Rr : Jet Mat) (S₀ : L' → Jet Mat) (f₀ : Jet Vec),
      OuterExactReference mode M C m₀ (ε ^ p)⁻¹ lam tau w (ε ^ p) σ
        ε α L 0 0 J Ω B a b bg A₀ Rr S₀ f₀
  tube : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
    (y : Space) ∈ acousticSphericalCap (pole i) (1 / 2) → ∀ u : Vec, ‖u‖ ≤ ε ^ p →
    let q : FiniteAcousticPoint := (acousticCapBackground (pole i) y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), u)
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧ ∀ z : Vec, c * (∑ j, z j ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α L 0 0 q).1 *ᵥ z)
  principal : ∀ i, ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere),
    (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) → ∀ u : Vec, ‖u‖ ≤ ε ^ p →
    FiniteAcousticOutgoingSlowPrincipalBounds mode ε α L 0 Ctr s₀
      (acousticCapBackground (pole i) y
        (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), u)

/-- Section 6.3, the Cauchy data on the initial graph `t = a`: the normalized differences of a
potential, differentiable at the points of the graph, and of a velocity. In every cap the array of
the data, read at the retraction, has words through the finite order `k` at most `σ`. -/
structure OuterExactCauchyData (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles) (a : ℝ)
    (potential velocity : Phys → ℝ) (σ : ℝ) (k : ℕ) {n : ℕ} (ρ : Fin n → Space → UnitSphere) :
    Prop where
  differentiable : ∀ z : Angles × Space, ‖z.2‖ = 1 → DifferentiableAt ℝ potential (a, z)
  words : ∀ i, ∃ (g : C(X, Vec)) (g₀ : List L' → C(X, Vec)),
    (∀ (θ : Angles) (y : UnitSphere), g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, (ρ i y : Space))) ∧
    OuterExactData J σ k g g₀

/-- One solution on the whole sphere from the evolutions in the caps. The
evolutions in the caps are the hypothesis `hev`, which is supplied below by the
comparison estimate in each normalization. -/
private theorem exists_solution_of_cap_evolutions {mode : FiniteGraphNormalization} {m : ℕ}
    (hm : 12 ≤ m) {C : ℝ} {m₀ : ℝ → ℝ} {lam tau w : ℝ} {p B₀ : ℕ} {σ ε α L J : ℝ} {Ω : Angles}
    {height reference potential velocity : Phys → ℝ} {a b c s₀ Ctr K : ℝ} {n : ℕ}
    {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : 4 ≤ J) (hab : a < b) (hc : 0 < c) (hnet : OuterExactNet pole ρ)
    (hcmp : OuterExactComparison mode (2 * (m - 1)) C m₀ lam tau w p σ ε α L J Ω height reference
      a b c s₀ Ctr pole ρ)
    (hs₀ : 0 < s₀) (hCtr : 0 ≤ Ctr) (hK : 16 ≤ ε * K) (hKC : 3 * Ctr ≤ ε * K)
    (hreach : outgoingReachSpeed K ε s₀ * (b - a) < J / 16)
    (hdata : OuterExactCauchyData mode ε J Ω a potential velocity σ (2 * m + 3) ρ)
    (hev : ∀ {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Vec)} {g₀ : List L' → C(X, Vec)}
      {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat} {S₀ : L' → Jet Mat} {f₀ : Jet Vec},
      OuterExactReference mode (2 * (m - 1)) C m₀ (ε ^ p)⁻¹ lam tau w (ε ^ p) σ
        ε α L 0 0 J Ω B a b bg A₀ Rr S₀ f₀ →
      ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
      (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
      OuterExactTube mode ε α L 0 0 B a b c (ε ^ p) → OuterExactData J σ (2 * m + 3) g g₀ →
      ∃ (G : List L' → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution mode hε.ne' α L 0 0 J Ω B a b c (2 * (m - 1)) g G V ∧
        ∀ t ∈ Icc a b, ∀ w : List L', w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ (B₀ + p)) :
    ∃ (G : List L' → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      OuterExactSolution mode ε α L 0 J Ω height reference a b c (2 * (m - 1)) G V ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
      (∀ t ∈ Icc a b, ∀ w : List L', w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ B₀) ∧
      OuterExactRegular a b (2 * (m - 1)) G := by
  have hεp : ε ^ (B₀ + p) ≤ ε ^ p := pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_left p B₀)
  have hεB : ε ^ (B₀ + p) ≤ ε ^ B₀ := pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right B₀ p)
  have hlocal (i : Fin n) : ∃ A : FiniteAcousticPatchEvolution mode hε.ne' α L 0 0 J Ω a
      (2 * (m - 1)), A.stop = b ∧ A.margin = c ∧
      A.region = {y : UnitSphere | (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)} ∧
      (∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
        A.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          outerExactCapBackground mode ε J Ω height reference (pole i) (ρ i) (t, (θ, y))) ∧
      (∀ (θ : Angles) (y : UnitSphere),
        A.initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, (ρ i y : Space))) ∧
      ∀ t ∈ Icc a b, ∀ w : List L', w.length ≤ m - 5 → ‖A.words w t‖ ≤ ε ^ (B₀ + p) := by
    let F := outerExactCapBackground mode ε J Ω height reference (pole i) (ρ i)
    have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε.ne' hcmp.height_smooth
      hcmp.reference_smooth hcmp.height_rate (hnet.smooth i) (hnet.mem i)
    have hper := acousticPhysicalTensorBackground_periodic mode ε J Ω hcmp.height_periodic
      hcmp.reference_periodic
    obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous
      (fun t s y u ↦ congrArg (acousticCapBackground (pole i) (ρ i y))
        (acousticPhysicalPeriodic_firstAngle hper t s (ρ i y : Space) u))
      (fun t u y s ↦ congrArg (acousticCapBackground (pole i) (ρ i y))
        (acousticPhysicalPeriodic_secondAngle hper t u (ρ i y : Space) s))
    obtain ⟨bg, A₀, Rr, S₀, f₀, hE⟩ := hcmp.bounds i B hB
    obtain ⟨g, g₀, hg, hgd⟩ := hdata.words i
    have hTube : OuterExactTube mode ε α L 0 0 B a b c (ε ^ p) := by
      intro t ht x u hu
      obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
      have hx : B t (traceCoverMap (θ, y)) = F (t, (θ, y)) := hB t θ y
      rw [hx]
      exact hcmp.tube i t ht θ (ρ i y) (hnet.mem i y) u hu
    obtain ⟨G, V, hG, hs⟩ := hev hE F hF hB hTube hgd
    exact ⟨{ stop := b
             time_pos := hab
             margin := c
             margin_pos := hc
             background := B
             ambient := F
             ambient_smooth := hF
             background_eq := hB
             initial := g
             words := G
             velocity := V
             equation := hG
             core := ∅
             core_compact := isCompact_empty
             region := {y : UnitSphere | (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)}
             region_open := continuous_subtypeVal.isOpen_preimage _ (isOpen_acousticSphericalCap _ _)
             core_subset_region := empty_subset _ }, rfl, rfl, rfl, hB, hg, hs⟩
  choose A hstop hmargin hregion hbg hin hsmall using hlocal
  have hread (i : Fin n) (t : ℝ) (θ : Angles) (y : UnitSphere) (hy : y ∈ (A i).region) :
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)) := by
    rw [hregion i] at hy
    rw [hbg i t θ y]
    simp only [outerExactCapBackground, hnet.eq_self i y hy]
  obtain ⟨G, V, hsol, htrace, hG⟩ := exists_outerExactSolution_of_patches mode
    (k := 2 * (m - 1)) hε (by linarith only [hJ]) (by omega) hs₀ hCtr hK hKC hab hc hreach
    height reference potential velocity hcmp.height_smooth hcmp.height_periodic
    hcmp.reference_smooth hdata.differentiable A (fun i ↦ (hstop i).ge) (fun i ↦ (hmargin i).ge) pole hregion
    hnet.net (fun i t _ θ y hy ↦ hread i t θ y hy)
    (fun i θ y hy ↦ by
      rw [hregion i] at hy
      rw [hin i θ y, hnet.eq_self i y hy])
    (fun i t ht x hx ↦ by
      obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
      have hx' : (A i).background t (traceCoverMap (θ, y)) = _ := hread i t θ y hx
      rw [hx']
      have hy : y ∈ (A i).region := hx
      rw [hregion i] at hy
      refine hcmp.principal i t ht θ y hy _ ?_
      exact (((A i).words [] t).norm_coe_le_norm _).trans
        ((hsmall i t (Ioo_subset_Icc_self ht) [] (Nat.zero_le _)).trans hεp))
  refine ⟨G, V, hsol, htrace, fun t ht w hw ↦ ?_, outerExactRegular_of_patches
    (by linarith only [hJ] : (0 : ℝ) < J).ne' A (fun i ↦ (hstop i).ge) hnet.net
    (hG [] (Nat.zero_le _))⟩
  refine (ContinuousMap.norm_le _ (pow_nonneg hε.le _)).mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := hnet.net x.2
  rw [hG w (by omega) i t ht x hi]
  exact (((A i).words w t).norm_coe_le_norm x).trans ((hsmall i t ht w hw).trans hεB)

/-- Section 6.3, the layer, for the undamped physical system on the whole sphere, `m ≥ 12`, `p ≥ 1`.
For every accuracy `B₀` there is an exponent `N`, chosen before `ε`, such that for all small `ε` the
following holds for every radius `J ≥ 4`. Assume `OuterExactComparison`, with one global reference,
in the normalization `transition`, with `lam = 1`, `tau = ε`, unit weight of the potential, a
constant lower bound `μ₀` for the time matrix, residual `ε ^ N` and margin `c ≥ ε ^ p`, and Cauchy
data on the tilted graph `r = a` at most `ε ^ N` through the finite order `2 m + 3`. Then there is a
solution on the whole sphere for `a ≤ r ≤ R₀` with these data, within `ε ^ B₀` of the comparison
through order `m - 5`, and its time matrix is at least the margin `c`. The start `a` is any number
in `[-M₁ log (1 / ε), R₀)`; in the application it is to be taken inside the region of exactness of
the interior solution, which is not used here. The condition `hreach` says that the distance
travelled is less than a sixteenth of the radius `J`. -/
theorem eventually_exists_outerExactTransitionSolution {m : ℕ} (hm : 12 ≤ m) {C μ₀ : ℝ}
    (hC : 0 < C) (hμ₀ : 0 < μ₀) (M₁ R₀ : ℝ) {p : ℕ} (hp : 1 ≤ p) (B₀ : ℕ) :
    ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {α L J : ℝ} {Ω : Angles}
      {height reference potential velocity : Phys → ℝ} {a c s₀ Ctr K : ℝ} {n : ℕ}
      {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere},
    4 ≤ J → -(M₁ * Real.log (1 / ε)) ≤ a → a < R₀ → ε ^ p ≤ c → OuterExactNet pole ρ →
    OuterExactComparison .transition (2 * (m - 1)) C (fun _ ↦ μ₀) 1 ε 1 p (ε ^ N) ε α L J Ω
      height reference a R₀ c s₀ Ctr pole ρ →
    0 < s₀ → 0 ≤ Ctr → 16 ≤ ε * K → 3 * Ctr ≤ ε * K →
    outgoingReachSpeed K ε s₀ * (R₀ - a) < J / 16 →
    OuterExactCauchyData .transition ε J Ω a potential velocity (ε ^ N) (2 * m + 3) ρ →
    ∃ (G : List L' → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      OuterExactSolution .transition ε α L 0 J Ω height reference a R₀ c (2 * (m - 1)) G V ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray .transition ε J Ω a potential velocity (θ, y)) ∧
      (∀ t ∈ Icc a R₀, ∀ w : List L', w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ B₀) ∧
      OuterExactRegular a R₀ (2 * (m - 1)) G := by
  obtain ⟨N, hN⟩ := eventually_outerExact_transition hm hC hμ₀ M₁ R₀ hp (B₀ + p)
  refine ⟨N, ?_⟩
  filter_upwards [hN, nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε h hε₁
  intro hε α L J Ω height reference potential velocity a c s₀ Ctr K n pole ρ hJ ha haR hcε hnet hcmp
    hs₀ hCtr hK hKC hreach hdata
  refine exists_solution_of_cap_evolutions hm hε hε₁.le hJ haR ((pow_pos hε p).trans_le hcε) hnet
    hcmp hs₀ hCtr hK hKC hreach hdata ?_
  intro B g g₀ bg A₀ Rr S₀ f₀ hE F hF hB hT hg
  obtain ⟨G, V, hG, hs, -⟩ := h hε hJ ha haR hcε hE F hF hB hT hg
  exact ⟨G, V, hG, hs⟩

/-- Section 6.3, the region beyond `s₀`, for the undamped physical system on the whole sphere, on
`[ε² R₀, 3 / 2]` in the normalization `outgoing`, `m ≥ 12`, `p ≥ 1`, `R₀ ≥ 1`, `ε² R₀ < 3 / 2`, `J ≥
4`. Assume `OuterExactComparison`, with one global reference, with the time matrix at least `μ₀ s`,
which is (6.9), residual `ε ^ N`, weights in `[ε ^ p, 1]` and margin `c ≥ ε ^ p`. The Cauchy data at
`s = ε² R₀` are a hypothesis; `eventually_exists_outerExactCrossing` obtains them from the
transition. No overlap of this interval with the region of exactness of the interior solution is
used. -/
theorem eventually_exists_outerExactOutgoingSolution {m : ℕ} (hm : 12 ≤ m) {C μ₀ : ℝ}
    (hC : 0 < C) (hμ₀ : 0 < μ₀) {p : ℕ} (hp : 1 ≤ p) (B₀ : ℕ) :
    ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {R₀ : ℝ}, 1 ≤ R₀ → ε ^ 2 * R₀ < 3 / 2 →
    ∀ {α L J : ℝ} {Ω : Angles} {height reference potential velocity : Phys → ℝ}
      {c lam tau w s₀ Ctr K : ℝ} {n : ℕ} {pole : Fin n → UnitSphere}
      {ρ : Fin n → Space → UnitSphere},
    4 ≤ J → ε ^ p ≤ c → ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ w → w ≤ 1 →
    OuterExactNet pole ρ →
    OuterExactComparison .outgoing (2 * (m - 1)) C (fun s ↦ μ₀ * s) lam tau w p (ε ^ N) ε α L J Ω
      height reference (ε ^ 2 * R₀) (3 / 2) c s₀ Ctr pole ρ →
    0 < s₀ → 0 ≤ Ctr → 16 ≤ ε * K → 3 * Ctr ≤ ε * K →
    outgoingReachSpeed K ε s₀ * (3 / 2 - ε ^ 2 * R₀) < J / 16 →
    OuterExactCauchyData .outgoing ε J Ω (ε ^ 2 * R₀) potential velocity (ε ^ N) (2 * m + 3) ρ →
    ∃ (G : List L' → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      OuterExactSolution .outgoing ε α L 0 J Ω height reference (ε ^ 2 * R₀) (3 / 2) c
        (2 * (m - 1)) G V ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G [] (ε ^ 2 * R₀) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray .outgoing ε J Ω (ε ^ 2 * R₀) potential velocity (θ, y)) ∧
      (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ w : List L', w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ B₀) ∧
      OuterExactRegular (ε ^ 2 * R₀) (3 / 2) (2 * (m - 1)) G := by
  obtain ⟨N, hN⟩ := eventually_outerExact_outgoing hm hC hμ₀ hp (B₀ + p)
  refine ⟨N, ?_⟩
  filter_upwards [hN, nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε h hε₁
  intro hε R₀ hR₀ haD α L J Ω height reference potential velocity c lam tau w s₀ Ctr K n pole ρ hJ hcε
    hlε hl₁ hτε hτ₁ hwε hw₁ hnet hcmp hs₀ hCtr hK hKC hreach hdata
  refine exists_solution_of_cap_evolutions hm hε hε₁.le hJ haD ((pow_pos hε p).trans_le hcε) hnet
    hcmp hs₀ hCtr hK hKC hreach hdata ?_
  intro B g g₀ bg A₀ Rr S₀ f₀ hE F hF hB hT hg
  obtain ⟨G, V, hG, hs, -⟩ := h hε hR₀ haD hJ hcε hlε hl₁ hτε hτ₁ hwε hw₁ hE F hF hB hT hg
  exact ⟨G, V, hG, hs⟩

end NLW
