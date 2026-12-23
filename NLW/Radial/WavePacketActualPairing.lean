module

public import NLW.Radial.JoinedSphericalCore

import all NLW.Radial.JoinedWavePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # The wave pairing for one harmonic and its adjoint

Lemma 5.5. The middle multiplier of a single harmonic is not symmetric: its adjoint is the middle
multiplier of the opposite harmonic. The integration by parts of the wave test therefore uses the
two cut relations of both multipliers and gives a bilinear identity, which can be summed over the
harmonics before taking real parts.
-/

public section

open scoped InnerProductSpace

namespace NLW

section Abstract

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : V →ₗ[ℂ] H)

local notation "End" => Module.End ℂ V
local notation "[" x "," y "]ₑ" => inner ℂ (e x) (e y)

/-- Lemma 5.5, for one harmonic. Here `M'` is the adjoint of the middle multiplier `M` on the common
domain, and both annihilate the angular load `K (X f + i u)` of the primitive mismatch. The angular
operator `K` need only be symmetric against the range of `M`, i.e. on the support of the chart
cutoff. The sum of the two orderings of the pairing of `-¼ K f` with `X M X u` is the paired spatial
commutator. -/
theorem inner_wavePacket_pairing_add (X M M' K : End)
    (hX : ∀ a b, [X a, b]ₑ = [a, X b]ₑ) (hM : ∀ a b, [M a, b]ₑ = [a, M' b]ₑ)
    (hK : ∀ a b, [K a, M b]ₑ = [a, K (M b)]ₑ) (hXK : Commute X K) {f u : V}
    (hcut : M (K (X f + Complex.I • u)) = 0) (hcut' : M' (K (X f + Complex.I • u)) = 0) :
    [-(1 / 4 : ℂ) • K f, (X * M * X) u]ₑ + [u, (X * M * X) (-(1 / 4 : ℂ) • K f)]ₑ =
      [u, ((Complex.I / 4 : ℂ) • waveSpatialDifference X M K) u]ₑ := by
  have hXK' : X (K f) = K (X f) := LinearMap.congr_fun hXK.eq f
  have h₁ : M (K (X f)) = -(Complex.I • M (K u)) := by
    rw [map_add, map_add, map_smul, map_smul] at hcut
    exact eq_neg_of_add_eq_zero_left hcut
  have h₂ : M' (K (X f)) = -(Complex.I • M' (K u)) := by
    rw [map_add, map_add, map_smul, map_smul] at hcut'
    exact eq_neg_of_add_eq_zero_left hcut'
  have hadj (a b : V) : [M' a, b]ₑ = [a, M b]ₑ := by
    rw [← inner_conj_symm, ← hM, inner_conj_symm]
  have hl : [K f, (X * M * X) u]ₑ = Complex.I * [u, (K * M * X) u]ₑ := by
    change [K f, X (M (X u))]ₑ = Complex.I * [u, K (M (X u))]ₑ
    rw [← hX, hXK', ← hadj, h₂, map_neg, map_smul, inner_neg_left, inner_smul_left, hadj, hK,
      Complex.conj_I]
    ring
  have hr : [u, (X * M * X) (K f)]ₑ = -(Complex.I * [u, (X * M * K) u]ₑ) := by
    change [u, X (M (X (K f)))]ₑ = -(Complex.I * [u, X (M (K u))]ₑ)
    rw [hXK', h₁, map_neg, map_neg, map_smul, map_smul, inner_neg_right, inner_smul_right]
  have hs : ((Complex.I / 4 : ℂ) • waveSpatialDifference X M K) u =
      (Complex.I / 4 : ℂ) • ((X * M * K) u - (K * M * X) u) := rfl
  rw [hs, map_smul (X * M * X)]
  simp only [map_smul, map_sub, inner_smul_left, inner_smul_right, inner_sub_right, hl, hr,
    map_neg, map_div₀, map_one, map_ofNat]
  ring

end Abstract

end NLW
