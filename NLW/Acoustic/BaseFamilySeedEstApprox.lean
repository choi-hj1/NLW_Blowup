module

public import NLW.Acoustic.BaseFamilySeedEstInward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first jet of the approximation with its layer part

Corollary 4.4 and Section 6.1. The correction of the radial background is the inward part plus the
tapered layer part. Each part has its own polynomial loss. The radial lower bound and the polynomial
jet bound hold for the sum, with constants fixed before `ε`.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space

/-- The bounds of a correction pass to larger constants and to a smaller range
of null heights. -/
theorem SeedCorrectionBounds.mono {b b' m m' ε K J low low' : ℝ} {Ω : Angles} {P : Cover → ℝ}
    (h : SeedCorrectionBounds b m ε K J low Ω P) (hb : b ≤ b') (hm : m ≤ m') (hlow : low ≤ low') :
    SeedCorrectionBounds b' m' ε K J low' Ω P :=
  ⟨fun θ κ hκ ↦ h.regular θ κ ⟨hlow.trans_lt hκ.1, hκ.2⟩,
    fun θ κ hκ y ↦ (h.value θ κ ⟨hlow.trans_lt hκ.1, hκ.2⟩ y).trans hb,
    fun θ κ hκ y ↦ (h.radial θ κ ⟨hlow.trans_lt hκ.1, hκ.2⟩ y).trans hb,
    fun θ κ hκ y ↦ (h.clock θ κ ⟨hlow.trans_lt hκ.1, hκ.2⟩ y).trans hm,
    fun θ κ hκ y w hw hy ↦ (h.tangential θ κ ⟨hlow.trans_lt hκ.1, hκ.2⟩ y w hw hy).trans hm⟩

/-- Corollary 4.4 and Section 6.1: the radial lower bound and the polynomial jet bound of the
tapered approximation for the sum of two corrections. The first is the inward part on `κ > a`, with
a loss proportional to `1 + |Ω|`, and the second is the layer part on `κ > low`. The frequency is
bounded by `W`. The constants of the conclusion do not depend on `ε`, the exponent or the frequency.
-/
theorem eventually_seedShellBase_first_jet_add {ℓ C C' T W : ℝ} (N N' : ℕ) (hℓ : 0 < ℓ)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hW : 0 ≤ W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      let J := nullSphereRadius (α * L)
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (a low : ℝ) (Ω : Angles) (P Q : Cover → ℝ), 1 / 2 ≤ low → a ≤ low → ‖Ω‖ ≤ W →
          SeedCorrectionBounds (C * ε) (C * (1 + ‖Ω‖) / ε ^ N) ε K J a Ω P →
          SeedCorrectionBounds (C' * ε) (T / ε ^ N') ε K J low Ω Q →
          (∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
            ContDiffAt ℝ 2 (P + Q) (θ, κ, (y : Space))) ∧
          ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * K), ∀ (y : UnitSphere)
            (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
            let q := acousticOuterFirst (scaledAcousticGraphJet J
              (seedShellBase K ε Ω (seedRadialPotential α L g) (P + Q) θ) 0 κ y e)
            (1 / 2) / max 1 κ ≤ q.1 ∧ ‖q‖ ≤ (516 + (C * (1 + W) + T)) / ε ^ (N + N') := by
  have hT' : 0 ≤ C * (1 + W) + T := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    eventually_seedShellBase_first_jet (C := C + C') (N + N') hℓ hT'] with ε hε hε₁ hjet
  intro p hp hround α L K J g hg hge hode a low Ω P Q hlow ha hΩ hP hQ
  have hε' : 0 < ε := hε
  have hε₁' : ε ≤ 1 := le_of_lt hε₁
  have hN : ε ^ (N + N') ≤ ε ^ N := pow_le_pow_of_le_one hε'.le hε₁' (Nat.le_add_right _ _)
  have hN' : ε ^ (N + N') ≤ ε ^ N' := pow_le_pow_of_le_one hε'.le hε₁' (Nat.le_add_left _ _)
  have h1 : C * (1 + ‖Ω‖) / ε ^ N ≤ C * (1 + W) / ε ^ (N + N') :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hΩ]) hC)
      (pow_pos hε' _) hN
  have h2 : T / ε ^ N' ≤ T / ε ^ (N + N') := div_le_div_of_nonneg_left hT (pow_pos hε' _) hN'
  have hsum := ((hP.mono le_rfl h1 ha).add (radialCut_pos hε') (hQ.mono le_rfl h2 le_rfl)).mono
    (b' := (C + C') * ε) (m' := (C * (1 + W) + T) / ε ^ (N + N')) (by rw [add_mul])
      (by rw [add_div]) le_rfl
  exact ⟨hsum.regular, hjet p hp hround g hg hge hode low Ω (P + Q) hlow hsum⟩

end NLW
