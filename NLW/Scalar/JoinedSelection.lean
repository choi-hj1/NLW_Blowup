module

public import NLW.Scalar.SourceNeumann

/-! # Joined weak solution selection

The source correction (9.44) joins the weak inverse on the larger region to the backward principal
inverse. The output space carries the regular norm after multiplication by the cutoff. Local tests
on Ω₁ (the ball `𝔹₁` of the paper) and the larger-region tests may have different types, with the
adjoint of the spatial multiplier sending local tests to the larger region.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NLW

variable {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
variable {V Y : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "X[" μ "]" => Lp ℂ 2 μ

variable (χ : V →ₗ[ℝ] Y) (P : V →ₗ[ℝ] V)
  (S : X[μ] →ₗ[ℝ] V) (Psrc : X[μ] →ₗ[ℝ] X[μ])

local notation "Q[" m ", " p "]" => ((LinearMap.id : X[m] →ₗ[ℝ] X[m]) - p)

variable (G : (Q[μ, Psrc]).range →ₗ[ℝ] V)

/-- Localize the sum of the projected larger-region solution and the
backward principal solution with complementary source. The domain of the
backward inverse is the range of the complementary source map. -/
@[expose] noncomputable def joinedField : X[μ] →ₗ[ℝ] Y :=
  χ.comp (P.comp S + G.comp (Q[μ, Psrc]).rangeRestrict)

/-- Evaluate the two branches of the localized field on a common source. -/
theorem joinedField_apply (u : X[μ]) :
    joinedField χ P S Psrc G u = χ (P (S u) + G ((Q[μ, Psrc]).rangeRestrict u)) := rfl

section WeakEquation

variable {Test LocalTest : Type*}
variable (Pstar : LocalTest → Test)
  (sourceTest : Test → X[μ] →ₗ[ℝ] ℂ) (localSourceTest : LocalTest → X[μ] →ₗ[ℝ] ℂ)
  (largeOperatorTest : Test → V →ₗ[ℝ] ℂ) (principalTest : LocalTest → V →ₗ[ℝ] ℂ)
  (operatorTest : LocalTest → Y →ₗ[ℝ] ℂ)
variable (E₁ E₂ : X[μ] →ₗ[ℝ] X[μ])

/-- The localized field has weak source `u + (E₁ + E₂) u` on Ω₁.
Here `hS` is the larger-region weak equation at the adjoint-projected test,
`hG` is the backward principal equation at the local test, and `hdual`
identifies the projected source pairing. The localized commutator and potential
identities use that the cutoff is one near the local test support. -/
theorem joinedField_weak_eq
    (hS : ∀ u φ, largeOperatorTest (Pstar φ) (S u) = sourceTest (Pstar φ) u)
    (hG : ∀ (g : (Q[μ, Psrc]).range) φ, principalTest φ (G g) = localSourceTest φ (g : X[μ]))
    (hdual : ∀ u φ, sourceTest (Pstar φ) u = localSourceTest φ (Psrc u))
    (hcomm : ∀ u φ, operatorTest φ (χ (P (S u))) =
      largeOperatorTest (Pstar φ) (S u) + localSourceTest φ (E₁ u))
    (hpotential : ∀ g φ, operatorTest φ (χ (G ((Q[μ, Psrc]).rangeRestrict g))) =
      principalTest φ (G ((Q[μ, Psrc]).rangeRestrict g)) + localSourceTest φ (E₂ g))
    (u : X[μ]) (φ : LocalTest) :
    operatorTest φ (joinedField χ P S Psrc G u) = localSourceTest φ (u + (E₁ + E₂) u) := by
  have hsplit : Psrc u + Q[μ, Psrc] u = u := by
    change Psrc u + (u - Psrc u) = u
    rw [add_comm, sub_add_cancel]
  change operatorTest φ (χ (P (S u) + G ((Q[μ, Psrc]).rangeRestrict u))) = _
  rw [map_add χ, map_add (operatorTest φ), hcomm, hpotential, hS, hG, hdual]
  calc
    _ = (localSourceTest φ (Psrc u) + localSourceTest φ (Q[μ, Psrc] u)) +
          (localSourceTest φ (E₁ u) + localSourceTest φ (E₂ u)) := add_add_add_comm _ _ _ _
    _ = _ := by rw [← map_add, hsplit, ← map_add, ← map_add]; rfl

end WeakEquation

variable (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
  (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
  (E₁ E₂ : X[μ] →ₗ[ℝ] X[μ]) {ε₁ ε₂ : ℝ}
  (h₁ : ∀ u, sourceXNorm μ H f W (E₁ u) ≤ ε₁ * sourceXNorm μ H f W u)
  (h₂ : ∀ u, sourceXNorm μ H f W (E₂ u) ≤ ε₂ * sourceXNorm μ H f W u)
  (hε : ε₁ + ε₂ ≤ 1 / 2)

local notation "R" => sourceNeumann hH hf hW hpos E₁ E₂ h₁ h₂ hε

/-- The real-linear selection obtained by applying both branches to the
Neumann-corrected source. -/
@[expose] noncomputable def joinedSelection : X[μ] →ₗ[ℝ] Y :=
  (joinedField χ P S Psrc G).comp (ContinuousLinearMap.toLinearMap R)

local notation "J" => joinedSelection χ P S Psrc G hH hf hW hpos E₁ E₂ h₁ h₂ hε

/-- With `F' = R F`, the selected field is `χ (P (S F') + G ((1 - Psrc) F'))`. -/
theorem joinedSelection_apply (F : X[μ]) :
    J F = χ (P (S (R F)) + G ((Q[μ, Psrc]).rangeRestrict (R F))) := by
  change joinedField χ P S Psrc G (R F) = _
  exact joinedField_apply χ P S Psrc G (R F)

/-- The selected field solves the full weak equation for every local test
with the original source. The inputs are the two branch equations, adjoint
duality of the source projection, and the localized commutator and potential
identities. -/
theorem joinedSelection_weak_eq
    {Test LocalTest : Type*} (Pstar : LocalTest → Test)
    (sourceTest : Test → X[μ] →ₗ[ℝ] ℂ) (localSourceTest : LocalTest → X[μ] →ₗ[ℝ] ℂ)
    (largeOperatorTest : Test → V →ₗ[ℝ] ℂ) (principalTest : LocalTest → V →ₗ[ℝ] ℂ)
    (operatorTest : LocalTest → Y →ₗ[ℝ] ℂ)
    (hS : ∀ u φ, largeOperatorTest (Pstar φ) (S u) = sourceTest (Pstar φ) u)
    (hG : ∀ (g : (Q[μ, Psrc]).range) φ, principalTest φ (G g) = localSourceTest φ (g : X[μ]))
    (hdual : ∀ u φ, sourceTest (Pstar φ) u = localSourceTest φ (Psrc u))
    (hcomm : ∀ u φ, operatorTest φ (χ (P (S u))) =
      largeOperatorTest (Pstar φ) (S u) + localSourceTest φ (E₁ u))
    (hpotential : ∀ g φ, operatorTest φ (χ (G ((Q[μ, Psrc]).rangeRestrict g))) =
      principalTest φ (G ((Q[μ, Psrc]).rangeRestrict g)) + localSourceTest φ (E₂ g))
    (F : X[μ]) (φ : LocalTest) :
    operatorTest φ (J F) = localSourceTest φ F := by
  change operatorTest φ (joinedField χ P S Psrc G (R F)) = localSourceTest φ F
  rw [joinedField_weak_eq χ P S Psrc G Pstar sourceTest localSourceTest
    largeOperatorTest principalTest operatorTest E₁ E₂ hS hG hdual hcomm hpotential]
  have heq := eq_sub_iff_add_eq.mp (sourceNeumann_apply_eq_sub hH hf hW hpos E₁ E₂ h₁ h₂ hε F)
  rw [heq]

/-- The regular norm of the selection is bounded by twice the sum of the two
localized branch constants times the original source norm. -/
theorem norm_joinedSelection_le {C₁ C₂ : ℝ≥0}
    (hreg₁ : ∀ u, ‖χ (P (S u))‖ ≤ (C₁ : ℝ) * sourceXNorm μ H f W u)
    (hreg₂ : ∀ u, ‖χ (G ((Q[μ, Psrc]).rangeRestrict u))‖ ≤ (C₂ : ℝ) * sourceXNorm μ H f W u)
    (F : X[μ]) :
    ‖J F‖ ≤ 2 * ((C₁ : ℝ) + (C₂ : ℝ)) * sourceXNorm μ H f W F := by
  change ‖χ (P (S (R F)) + G ((Q[μ, Psrc]).rangeRestrict (R F)))‖ ≤ _
  rw [map_add χ]
  calc
    _ ≤ ‖χ (P (S (R F)))‖ + ‖χ (G ((Q[μ, Psrc]).rangeRestrict (R F)))‖ := norm_add_le _ _
    _ ≤ (C₁ : ℝ) * sourceXNorm μ H f W (R F) +
          (C₂ : ℝ) * sourceXNorm μ H f W (R F) := add_le_add (hreg₁ _) (hreg₂ _)
    _ = ((C₁ : ℝ) + (C₂ : ℝ)) * sourceXNorm μ H f W (R F) := (add_mul _ _ _).symm
    _ ≤ ((C₁ : ℝ) + (C₂ : ℝ)) * (2 * sourceXNorm μ H f W F) :=
      mul_le_mul_of_nonneg_left (sourceXNorm_sourceNeumann_le hH hf hW hpos E₁ E₂ h₁ h₂ hε F)
        (add_nonneg C₁.coe_nonneg C₂.coe_nonneg)
    _ = _ := by rw [← mul_assoc, mul_comm ((C₁ : ℝ) + (C₂ : ℝ)) 2]

/-- The selection maps a closed real source subspace into the chosen real
output subspace when both errors and the constituent maps preserve the
corresponding subspaces. The complementary source map inherits preservation
from the source projection. -/
theorem joinedSelection_mapsTo
    (M : Submodule ℝ X[μ]) (N : Submodule ℝ V) (K : Submodule ℝ Y)
    (hclosed : IsClosed (M : Set X[μ]))
    (hE₁ : Set.MapsTo E₁ M M) (hE₂ : Set.MapsTo E₂ M M)
    (hPsrc : Set.MapsTo Psrc M M) (hS : Set.MapsTo S M N)
    (hG : Set.MapsTo G (M.comap (Q[μ, Psrc]).range.subtype) N)
    (hP : Set.MapsTo P N N) (hχ : Set.MapsTo χ N K) :
    Set.MapsTo J M K := by
  intro F hF
  have hR : R F ∈ M := sourceNeumann_mapsTo hH hf hW hpos E₁ E₂ h₁ h₂ hε M hclosed hE₁ hE₂ hF
  rw [joinedSelection_apply]
  have hQ : (Q[μ, Psrc]).rangeRestrict (R F) ∈ M.comap (Q[μ, Psrc]).range.subtype :=
    M.sub_mem hR (hPsrc hR)
  exact hχ (N.add_mem (hP (hS hR)) (hG hQ))

end NLW
