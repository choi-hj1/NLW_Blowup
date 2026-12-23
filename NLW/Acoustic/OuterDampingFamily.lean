module

public import NLW.Acoustic.OuterDampingProfile
import NLW.Acoustic.OuterDampingLimit
import NLW.Acoustic.OuterDampingStart
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The damping family of the outer solution

Corollary 6.4, the limit `δ → 0`: an exact undamped outer solution and a family of interior phases
which converges near its first graph give, for all small dampings, exact outer solutions at these
dampings on the whole interval up to the light cone. They continue the interior phases. They are
close to the undamped solution with a prescribed number of derivatives, and they converge to the
undamped one.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingFamily : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ}

/-- The profiles `U δ` for the dampings `0 ≤ δ ≤ cap`. The profile `U δ` has
`N` derivatives, is the interior phase at the heights not below the first
graph, solves the scaled equation at the damping `δ` between `-1/4` and the
first graph, and differs there from the undamped graph by at most `ϱ` with
`n₀` derivatives. The profiles converge uniformly as `δ → 0`. Along each
profile the time coefficient of the moving graphs is at least half of the
lower bound of the undamped time matrix. -/
structure OuterDampingProfiles (u : OuterDampingUndamped k ε α ℓ J a D Ω) (base : ℝ → P → ℝ)
    (cap ϱ : ℝ) (n₀ N : ℕ) (U : ℝ → P → ℝ) : Prop where
  regular : ∀ δ ∈ Icc 0 cap, ∀ q : P, q.2.2 ≠ 0 → ContDiffAt ℝ N (U δ) q
  periodic : ∀ δ ∈ Icc 0 cap, AcousticPhysicalPeriodic (U δ)
  interior : ∀ δ ∈ Icc 0 cap, ∀ (θ : ℝ × ℝ) (y : UnitSphere) (κ : ℝ),
    u.height (a, θ, (y : Space)) ≤ κ →
      U δ =ᶠ[𝓝 (κ, θ, (y : Space))] fun z ↦ base δ (dampingUnitMap z)
  equation : ∀ δ ∈ Icc 0 cap, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    ∀ κ ∈ Ioo (-(1 / 4)) (u.height (a, θ, (y : Space))),
      scaledAcousticGraphRhs α ℓ δ (fun s ↦ U δ (dampingOrbit ε Ω θ s)) 0 κ y = 0
  close : ∀ δ ∈ Icc 0 cap, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    ∀ κ ∈ Ico (-(1 / 4)) (u.height (a, θ, (y : Space))), ∀ i ≤ n₀,
      ‖iteratedFDeriv ℝ i (fun q ↦ U δ q - u.graph (dampingUnitMap q)) (κ, θ, (y : Space))‖ ≤ ϱ
  limit : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 (min δ₀ cap), ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    ∀ κ ∈ Ico (-(1 / 4)) (u.height (a, θ, (y : Space))),
      |U δ (κ, θ, (y : Space)) - U 0 (κ, θ, (y : Space))| ≤ τ
  time_lower : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Ioo a D, ∀ (θ : ℝ × ℝ) (pole y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4)),
    let x : P := (t, θ, (y : Space))
    (-(1 / 4) : ℝ) < u.height x →
    let jet := scaledAcousticGraphJet (nullSphereRadius (α * ℓ))
      (fun s ↦ U δ (dampingOrbit ε Ω θ s)) 0 (u.height x) y (acousticCapBasis pole y hy)
    u.mass / 2 ≤ (acousticOuterPhysicalSignedPrincipal .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε u.height x) α ℓ (u.height x)
      (acousticOuterFirst jet) (acousticPhysicalSectionGradient J Ω u.height x)
      (acousticCapRotationCoordinates pole y)).1

/-- Corollary 6.4, the limit `δ → 0`. Let `u` be an exact undamped outer solution whose last graph
lies beyond the light cone, and let the interior phases `base δ` converge to it near the first
graph. For every accuracy `ϱ > 0` and all orders `n₀ ≤ N` with `2 ≤ N` and `N + 2 n₀ + 36 ≤ k`, and
if `0 ≤ low`, there are exact outer solutions for all dampings in an interval `[0, cap']`. -/
theorem OuterDampingInterior.exists_profiles {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    {low high cap : ℝ} {base : ℝ → P → ℝ} (I : OuterDampingInterior u low high cap base)
    (hlow : 0 ≤ low)
    (hstop : ∀ (θ : ℝ × ℝ) (y : UnitSphere), u.height (D, θ, (y : Space)) < -(1 / 4))
    {n₀ N : ℕ} (hN : 2 ≤ N) (hN' : n₀ ≤ N) (hk : N + 2 * n₀ + 36 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧ ∃ U : ℝ → P → ℝ, OuterDampingProfiles u base cap' ϱ n₀ N U := by
  let σ := FiniteGraphNormalization.outgoing.potentialVariationScale ε
  let m := n₀ + 12
  let n := N + 2 * n₀ + 34
  obtain ⟨K, hK, hKb⟩ := u.exists_profile_close (n := n₀) (by omega)
  let η := ϱ / (2 * (K + 1))
  have hη : 0 < η := by positivity
  have hKη : K * (η + η) ≤ ϱ := by
    have h : η * (2 * (K + 1)) = ϱ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h, hη]
  obtain ⟨cap', hcap', hle, f, hf, hfp, hfc, ⟨C⟩⟩ := I.exists_caps (m := m) (n := n) (by omega)
    (by omega) (by omega) hη hη
  obtain ⟨e, he, hstop'⟩ := u.exists_stop_gap hstop
  have hr₂ : 2 ≤ n - 5 := by omega
  have hr₁ : 1 ≤ n - 5 := by omega
  have hNr : ((N : ℕ) : ℕ∞ω) ≤ (n - 5 : ℕ) := by exact_mod_cast (by omega : N ≤ n - 5)
  have hsub {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans hle⟩
  have hex (δ : ℝ) : ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)) (tm t₁ : ℝ),
      δ ∈ Icc 0 cap' → C.Glued δ G V ∧
        DampingPieces u.height f (base δ) (fun z ↦ dampingLift (G []) z 0) σ a tm t₁ D e := by
    by_cases hδ : δ ∈ Icc 0 cap'
    · obtain ⟨G, V, h⟩ := C.exists_glued hr₁ hf hδ
      obtain ⟨tm, t₁, hp⟩ := h.exists_pieces I hle (by omega) hr₁ hf hfp hδ he hstop'
      exact ⟨G, V, tm, t₁, fun _ ↦ ⟨h, hp⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ 0, 0, 0, fun h ↦ (hδ h).elim⟩
  choose G V tm t₁ hall using hex
  let U (δ : ℝ) : P → ℝ := dampingContinued u f (base δ) (G δ) (tm δ) e
  have hb (δ : ℝ) (hδ : δ ∈ Icc 0 cap') : ContDiff ℝ 2 (base δ) :=
    (I.smooth δ (hsub hδ)).of_le (by exact_mod_cast (by omega : 2 ≤ k))
  have hper (δ : ℝ) (hδ : δ ∈ Icc 0 cap') : AcousticPhysicalPeriodic (U δ) :=
    (hall δ hδ).2.profile_periodic u.height_periodic hfp (I.periodic δ (hsub hδ))
      (dampingLift_periodic _)
  refine ⟨cap', hcap', hle, U, ?_⟩
  refine
    { regular := fun δ hδ q hq ↦ ?_
      periodic := hper
      interior := fun δ hδ θ y κ hκ ↦ (hall δ hδ).2.eventuallyEq_interior θ y hκ
        (hlow.trans ((I.low_lt θ y).le.trans hκ))
      equation := fun δ hδ θ y κ hκ ↦ ?_
      close := fun δ hδ θ y κ hκ i hi ↦ ?_
      limit := ?_
      time_lower := fun δ hδ t ht θ pole y hy ↦ ?_ }
  · obtain ⟨h, hp⟩ := hall δ hδ
    refine hp.contDiffAt_profile hf ((I.smooth δ (hsub hδ)).of_le
      (by exact_mod_cast (by omega : N ≤ k))) (fun z hz hz0 ↦ ?_) hq
    exact contDiffAt_pi.mp ((h.contDiffAt_lift hf hδ hz hz0).of_le hNr) 0
  · obtain ⟨h, hp⟩ := hall δ hδ
    obtain ⟨t, ht, hte⟩ := hp.exists_slab_time θ y ⟨hκ.1.le, hκ.2⟩
    have hrhs := h.scaledAcousticGraphRhs_eq_zero hr₂ hf hδ (hb δ hδ) ht θ y
      (hp.eventually_reads h hr₂ hf hδ (hb δ hδ) ht θ y (hte.symm ▸ hκ.1))
    rw [hte] at hrhs
    exact hrhs
  · obtain ⟨h, hp⟩ := hall δ hδ
    let W : P → ℝ := fun q ↦ U δ q - u.graph (dampingUnitMap q)
    have hW : AcousticPhysicalPeriodic W := fun j q ↦ by
      have h₁ : U δ (q + acousticPhysicalAnglePeriod j) = U δ q := hper δ hδ j q
      have h₂ : u.graph (dampingUnitMap (q + acousticPhysicalAnglePeriod j)) =
          u.graph (dampingUnitMap q) := by
        rw [DampingPieces.dampingUnitMap_add_period]
        exact u.graph_periodic j _
      change U δ (q + _) - u.graph (dampingUnitMap (q + _)) = _
      rw [h₁, h₂]
    obtain ⟨p₁, p₂⟩ := damping_norm_iteratedFDeriv_periodic (height := fun _ ↦ κ)
      (fun _ _ ↦ rfl) hW i 0 (y : Space)
    have q₁ := acousticPhysicalPeriodic_firstAngle u.height_periodic a
    have q₂ := acousticPhysicalPeriodic_secondAngle u.height_periodic a
    obtain ⟨θ', hθ', hrep⟩ := exists_angle_representative
      (g := fun θ : ℝ × ℝ ↦ (‖iteratedFDeriv ℝ i W (κ, θ, (y : Space))‖,
        u.height (a, θ, (y : Space))))
      (fun s r ↦ Prod.ext (p₁ s r) (q₁ s y r)) (fun r s ↦ Prod.ext (p₂ r s) (q₂ r y s)) θ
    have h₁ : ‖iteratedFDeriv ℝ i W (κ, θ, (y : Space))‖ =
        ‖iteratedFDeriv ℝ i W (κ, θ', (y : Space))‖ := congrArg Prod.fst hrep
    have h₂ : u.height (a, θ, (y : Space)) = u.height (a, θ', (y : Space)) :=
      congrArg Prod.snd hrep
    change ‖iteratedFDeriv ℝ i W (κ, θ, (y : Space))‖ ≤ ϱ
    rw [h₁]
    obtain ⟨t, ht, hte⟩ := hp.exists_slab_time θ' y (h₂ ▸ hκ)
    have hle' := hKb h hf hδ hη.le hη.le (by omega) (by omega) hfc hp t ht θ' hθ' y
      (hte.symm ▸ hκ.1) i hi
    rw [hte] at hle'
    exact hle'.trans hKη
  · intro τ hτ
    have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
    obtain ⟨δ₀, hδ₀, hlim⟩ := C.words_limit I (by omega) hf hcap' hle (by omega) (by omega)
      (τ / (|σ| + 1)) (by positivity)
    refine ⟨δ₀, hδ₀, fun δ hδ θ y κ hκ ↦ ?_⟩
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩
    obtain ⟨h, hp⟩ := hall δ hδ'
    obtain ⟨h₀, hp₀⟩ := hall 0 h0
    let ξ : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hy0 : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)
    obtain ⟨t, ht, hte⟩ := hp.exists_slab_time θ y hκ
    have hN : dampingUnitMap (κ, θ, (y : Space)) = (κ, θ, (y : Space)) := dampingUnitMap_coe κ θ y
    have hτ' : dampingTime u.height (κ, θ, (y : Space)) = t := by
      have := dampingTime_height u.height_smooth u.height_rate (t, θ, (y : Space))
      rwa [show u.height (t, θ, (y : Space)) = κ from hte] at this
    have hread {δ' : ℝ} (hδ'' : δ' ∈ Icc 0 cap') :
        U δ' (κ, θ, (y : Space)) = f (κ, θ, (y : Space)) + σ * G δ' [] t ξ 0 := by
      have hsl := ((hall δ' hδ'').2.eventuallyEq_slab (q := (κ, θ, (y : Space))) hy0 ht
        (by rw [hN]; exact hte)).eq_of_nhds
      refine hsl.trans ?_
      simp only [hN, hτ']
      rw [dampingCutoff_eq_one he (by linarith only [hκ.1, he]), one_mul]
      exact congrArg (fun v : Vec ↦ f (κ, θ, (y : Space)) + σ * v 0)
        (dampingLift_unit (G δ' []) (z := (t, θ, (y : Space))) hyn)
    obtain ⟨i, hi⟩ := C.cover y
    have htI := Ioo_subset_Icc_self ht
    have e₁ := h.words_eq [] (Nat.zero_le _) i t htI ξ hi
    have e₂ := h₀.words_eq [] (Nat.zero_le _) i t htI ξ hi
    have hd := hlim δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ i t htI ξ
    rw [← e₁, ← e₂] at hd
    have hd₀ : |G δ [] t ξ 0 - G 0 [] t ξ 0| ≤ τ / (|σ| + 1) :=
      (norm_le_pi_norm (G δ [] t ξ - G 0 [] t ξ) 0).trans hd
    rw [hread hδ', hread h0, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left hd₀ (abs_nonneg _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hτ, abs_nonneg σ]
  · intro x hκ
    obtain ⟨h, hp⟩ := hall δ hδ
    exact h.time_lower hr₂ hf hδ (hb δ hδ) ht θ pole y hy
      (hp.eventually_reads h hr₂ hf hδ (hb δ hδ) ht θ y hκ)

end NLW
