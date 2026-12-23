module

public import NLW.Acoustic.SeedLinearizedLetter
public import NLW.Acoustic.SeedTrialOpLetterSmooth
import NLW.Acoustic.SeedLinearizedOuterSum
import NLW.Acoustic.SeedTrialOpOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scaled residual in the rotations of the sphere

Section 3.1, (3.5) and Section 6.1. The residual of the scaled equation at a point is a function of
the first and second derivatives of the graph along `∂_κ`, `∂_a` (`a` is the slow time) and the
rotations of the sphere. This function has derivatives bounded by a power of the bounds of the
derivatives, where the denominators do not vanish, and it is smooth there.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open ScaledAcousticJet

local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

/-- The part of the undamped scaled residual without second derivatives, through the contractions of
the first derivatives. -/
@[expose] noncomputable def seedSourceLower (α L κ : ℝ) (b : SeedTrialOpInv) : ℝ :=
  2 * (L * (chartDenom α L κ)⁻¹) + (α - 2 * (α * (L * (κ * (chartDenom α L κ)⁻¹)))) * b.R +
    α * ((1 - α * (κ * b.R)) * ((b.R * b.R + angularCoeffκ α L κ * b.s) *
      (b.numerator α L κ)⁻¹))

/-- The undamped scaled residual through the first derivatives `p` and the second derivatives `H`
along `∂_κ, ∂_a` and the rotations. -/
@[expose] noncomputable def seedSourceRhs (α L κ : ℝ) (p : Frame → ℝ) (H : Frame → Frame → ℝ) : ℝ :=
  seedTrialOpPrincipal α L κ (seedTrialOpInvOf p 0) (seedTrialOpArgOf p 0 0 H) +
    seedSourceLower α L κ (seedTrialOpInvOf p 0)

/-- The part of the scaled residual without second derivatives. -/
private theorem residual_zero_eq (α L κ : ℝ) (X : AcousticOuterFirstJet) :
    acousticOuterResidual α L κ 0 X 0 = 2 * (L * (chartDenom α L κ)⁻¹) +
      (α - 2 * (α * (L * (κ * (chartDenom α L κ)⁻¹)))) * X.1 +
        α * ((1 - α * (κ * X.1)) * ((X.1 * X.1 + angularCoeffκ α L κ *
          (X.2.2.1 * X.2.2.1 + X.2.2.2 * X.2.2.2)) * (acousticOuterNumerator α L κ X)⁻¹)) := by
  rw [acousticOuterResidual_eq]
  simp only [numeratorκ_acousticOuterJet, gradGNumerator_acousticOuterJet, numeratorA_acousticOuterJet,
    Pi.zero_apply, div_eq_mul_inv]
  ring

/-- Section 3.1, (3.5): the undamped scaled residual of a graph `G` of class `C²` at a point, in any
orthonormal frame with first vector `y`, through the derivatives along the rotations.
-/
theorem acousticOuterResidual_eq_seedSourceRhs (α L : ℝ) {J a κ : ℝ} {y : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : Chart → ℝ} (he : e 0 = (y : Space))
    (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) :
    acousticOuterResidual α L κ 0 (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J G a κ y e)) =
      seedSourceRhs α L κ (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y) := by
  have h₁ := acousticOuterPrincipal_eq_seedTrialOpPrincipal (J := J) α L he hG hG
  obtain ⟨h₂, -, -, -⟩ := seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := G) (V := G) he
  have h₃ := residual_zero_eq α L κ (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e))
  have hs : (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) 0).s =
      (scaledAcousticGraphJet J G a κ y e).G₁ * (scaledAcousticGraphJet J G a κ y e).G₁ +
        (scaledAcousticGraphJet J G a κ y e).G₂ * (scaledAcousticGraphJet J G a κ y e).G₂ := h₂
  have hR : (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) 0).R =
      (scaledAcousticGraphJet J G a κ y e).R := rfl
  have hN : (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) 0).numerator α L κ =
      acousticOuterNumerator α L κ (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) := by
    rw [SeedTrialOpInv.numerator, hs, hR]
    simp only [acousticOuterNumerator, numerator, gradSq, acousticOuterJet, acousticOuterFirst]
    ring
  have h₄ : acousticOuterResidual α L κ 0 (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) 0 =
      seedSourceLower α L κ (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) 0) := by
    rw [h₃, seedSourceLower, hN, hs, hR]
    rfl
  have h₆ : seedTrialOpPrincipal α L κ
      (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y))
      (seedTrialOpArgOf (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y)
        (seedLinearizedFirst J G a κ y) (seedLinearizedIterated J G a κ y)) =
      seedTrialOpPrincipal α L κ (seedTrialOpInvOf (seedLinearizedFirst J G a κ y) 0)
        (seedTrialOpArgOf (seedLinearizedFirst J G a κ y) 0 0 (seedLinearizedIterated J G a κ y)) := by
    simp only [seedTrialOpPrincipal, SeedTrialOpInv.numerator, SeedTrialOpInv.slope, seedTrialOpInvOf,
      seedTrialOpArgOf]
  rw [seedSourceRhs, ← h₆, ← h₁, ← h₄, acousticOuterPrincipal, sub_add_cancel]

section Bounds

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The part without second derivatives has polynomially bounded derivatives. -/
private theorem exists_lower_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ {Λ η α L : ℝ} {κ : D → ℝ} {b : D → SeedTrialOpInv} {x : D},
    SeedTrialOpInvData m j k Λ η α α L κ b b x →
    SeedTrialOpPair m Λ η N (fun y => seedSourceLower α L (κ y) (b y))
      (fun y => seedSourceLower α L (κ y) (b y)) x := by
  obtain ⟨n₁, h₁⟩ := exists_seedTrialOp_chart_pair (D := D) m k
  obtain ⟨n₂, h₂⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨n₃, h₃⟩ := exists_seedTrialOp_angularRadial_pair (D := D) m k
  apply Exists.intro
  intro Λ η α L κ b x h
  have s := h.scale
  have a := s.alpha_pair x
  have one := s.test_pair (c := 1) (by norm_num) x
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hd := h₁ s h.height h.gap.chart h.gap'.chart
  have hb := h₂ s h.height h.gap.chart h.gap'.chart
  have hb' := h₃ s h.height h.gap.chart h.gap'.chart
  have hn := s.sub (s.sub (s.mul two h.R) (s.mul a (s.mul h.height_pair (s.mul h.R h.R))))
    (s.mul a (s.mul hb h.s))
  have hi := hn.inv_of_le s.threshold s.eta h.gap.numerator h.gap'.numerator
  exact s.add (s.add (s.mul two (s.mul (s.scale_pair x) hd))
    (s.mul (s.sub a (s.mul two (s.mul a (s.mul (s.scale_pair x) (s.mul h.height_pair hd))))) h.R))
    (s.mul a (s.mul (s.sub one (s.mul a (s.mul h.height_pair h.R)))
      (s.mul (s.add (s.mul h.R h.R) (s.mul hb' h.s)) hi)))

/-- Section 6.1: the derivatives through order `m` of the scaled residual are at most a power of the
bounds `Λ ^ k` of the derivatives through order `m` of the height and of the first and second
derivatives of the graph, where the three denominators are bounded below. The exponent depends on
`m`, `j`, `k` only. -/
theorem exists_seedSourceRhs_jet (m j k : ℕ) : ∃ N : ℕ,
    ∀ {Λ α L : ℝ} {κ : D → ℝ} {p : D → Frame → ℝ} {H : D → Frame → Frame → ℝ} {x : D},
    seedTrialOpThreshold m ≤ Λ → |α| ≤ 1 → |L| ≤ 1 → SeedTrialOpJet m κ x (Λ ^ k) →
    (∀ n, SeedTrialOpJet m (fun y => p y n) x (Λ ^ k)) →
    (∀ n l, SeedTrialOpJet m (fun y => H y n l) x (Λ ^ k)) →
    SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x) 0) →
      SeedTrialOpJet m (fun y => seedSourceRhs α L (κ y) (p y) (H y)) x (Λ ^ N) := by
  obtain ⟨N₁, h₁⟩ := exists_seedTrialOpPrincipal_pair (D := D) m j (42 * k + 41)
  obtain ⟨N₂, h₂⟩ := exists_lower_pair (D := D) m j (42 * k + 41)
  refine ⟨N₁ + N₂ + 1, fun {Λ α L κ p H x} hΛ hα hL hκ hp hH hg => ?_⟩
  have s : SeedTrialOpOuterScale m Λ 1 α α L := ⟨hΛ, zero_le_one, hα, hα, by simp, hL⟩
  have h0 : ∀ n : Frame, SeedTrialOpPair m Λ 1 k (fun _ : D => (0 : Frame → ℝ) n)
      (fun _ => (0 : Frame → ℝ) n) x := fun n =>
    .const (abs_zero.trans_le (pow_nonneg s.nonneg k)) s.nonneg s.eta
  have data : SeedTrialOpLetterData m j k Λ 1 α α L κ p p 0 0 x :=
    ⟨s, hκ, fun n => .same (hp n) s.nonneg s.eta, fun n l => h0 l, hg, hg⟩
  exact ((h₁ data.inv (data.arg (q := fun _ => 0) (q' := fun _ => 0) (K := H) (K' := H) h0
    fun n l => .same (hH n l) s.nonneg s.eta)).add (h₂ data.inv) s.two_le s.eta).left

/-- The scaled residual is a smooth function of the point where the height and the derivatives of the
graph are smooth and the three denominators do not vanish. -/
theorem contDiffAt_seedSourceRhs {j : ℕ} {Λ α L : ℝ} {κ : D → ℝ} {p : D → Frame → ℝ}
    {H : D → Frame → Frame → ℝ} {x : D} (hα : |α| ≤ 1) (hL : |L| ≤ 1) (hΛ : 0 ≤ Λ)
    (hκ : ContDiffAt ℝ ∞ κ x) (hp : ∀ n, ContDiffAt ℝ ∞ (fun y => p y n) x)
    (hH : ∀ n l, ContDiffAt ℝ ∞ (fun y => H y n l) x)
    (hg : SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x) 0)) :
    ContDiffAt ℝ ∞ (fun y => seedSourceRhs α L (κ y) (p y) (H y)) x := by
  refine contDiffAt_infty.2 fun m => ?_
  obtain ⟨N, hN⟩ := exists_seedSourceRhs_jet (D := D) m j 1
  obtain ⟨A, h₁, h₂, h₃, h₄, h₅⟩ := ((exists_seedTrialOpJet hκ m).and
    ((eventually_all.2 fun n => exists_seedTrialOpJet (hp n) m).and
      ((eventually_all.2 fun n => eventually_all.2 fun l => exists_seedTrialOpJet (hH n l) m).and
        ((eventually_ge_atTop (seedTrialOpThreshold m)).and (eventually_ge_atTop Λ))))).exists
  exact (hN h₄ hα hL (by rwa [pow_one]) (fun n => by rw [pow_one]; exact h₂ n)
    (fun n l => by rw [pow_one]; exact h₃ n l) (hg.mono hΛ h₅)).smooth

end Bounds

end NLW
