module

public import NLW.Acoustic.OuterExactSphere
public import NLW.Acoustic.BaseFamilyOuterPrefixReference
import Mathlib.Tactic.Positivity

/-! # Weaker forms of the bounds of a comparison

Section 6.2, (6.9). The bounds of a comparison through some order hold through every smaller order,
with a larger constant, a larger exponent of the polynomial bounds, a larger residual and a smaller
lower bound of the time matrix.

The results summarized here hold under the hypotheses of `OuterExactComparison.outerExact_mono`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The bounds of `OuterExactComparison` through order `M` with the constants `C`, `p`, `σ`, `c` imply
those through order `M' ≤ M` with `C' ≥ C`, `p' ≥ p`, `σ' ≥ σ` and `c' ≤ c`, for `0 < ε ≤ 1` and `lam, tau ≥ 0`. -/
theorem OuterExactComparison.outerExact_mono {mode : FiniteGraphNormalization} {M M' p p' : ℕ}
    {C C' : ℝ} {m₀ : ℝ → ℝ} {lam tau w σ σ' ε α L J : ℝ} {Ω : Angles} {height reference : Phys → ℝ}
    {a b c c' s₀ Ctr : ℝ} {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height reference a b c s₀ Ctr pole ρ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : M' ≤ M) (hC : C ≤ C') (hp : p ≤ p') (hσ : σ ≤ σ') (hc : c' ≤ c)
    (hlam : 0 ≤ lam) (htau : 0 ≤ tau) :
    OuterExactComparison mode M' C' m₀ lam tau w p' σ' ε α L J Ω height reference a b c' s₀ Ctr pole ρ := by
  have hpow : ε ^ p' ≤ ε ^ p := pow_le_pow_of_le_one hε.le hε₁ hp
  have hinv : (ε ^ p)⁻¹ ≤ (ε ^ p')⁻¹ := inv_anti₀ (pow_pos hε _) hpow
  refine ⟨h.height_smooth, h.height_periodic, h.height_rate, h.reference_smooth, h.reference_periodic,
    fun i B hB ↦ ?_, fun i t ht θ y hy u hu ↦ ?_, fun i t ht θ y hy u hu ↦ h.principal i t ht θ y hy u (hu.trans hpow)⟩
  · obtain ⟨bg, A₀, Rr, S₀, f₀, H⟩ := h.bounds i B hB
    exact ⟨bg, A₀, Rr, S₀, f₀,
      { background := H.background.mono_right le_rfl hM
        background_nil := H.background_nil
        background_le := fun t ht x q hq ↦ (H.background_le t ht x q (hq.trans hM)).trans hinv
        mass_jets := H.mass_jets.mono_right le_rfl hM
        reaction_jets := H.reaction_jets.mono_right le_rfl hM
        flux_jets := fun j ↦ (H.flux_jets j).mono_right le_rfl hM
        forcing_jets := H.forcing_jets.mono_right le_rfl hM
        read := H.read
        words := fun t ht x ↦
          { mass := fun q h₀ hq ↦ ((H.words t ht x).mass q h₀ (hq.trans hM)).trans
              (mul_le_mul_of_nonneg_right hC htau)
            flux := fun j q h₀ hq ↦ ((H.words t ht x).flux j q h₀ (hq.trans hM)).trans
              (mul_le_mul_of_nonneg_right hC hlam)
            reaction := fun q hq ↦ ((H.words t ht x).reaction q (hq.trans hM)).trans hC
            rotation := fun j ↦ ((H.words t ht x).rotation j).trans hC }
        angular := fun t ht x j ↦ (H.angular t ht x j).trans hC
        residual := fun t ht x q hq ↦ (H.residual t ht x q (hq.trans hM)).trans hσ
        domain := fun t ht x u hu ↦ H.domain t ht x u (hu.trans hpow)
        derivative_le := fun t ht x u hu i hi ↦
          (H.derivative_le t ht x u (hu.trans hpow) i (hi.trans (Nat.succ_le_succ hM))).trans hinv
        mass_lower := fun t ht x u hu ↦ H.mass_lower t ht x u (hu.trans hpow) }⟩
  · obtain ⟨hd, hm⟩ := h.tube i t ht θ y hy u (hu.trans hpow)
    refine ⟨hd, fun z ↦ le_trans ?_ (hm z)⟩
    exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

end NLW
