module

public import NLW.Acoustic.SeedLinearizedMain
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two operator identities of the acoustic section for the trial fields of the seed

Theorem 3. The dampings `δ` are chosen after `ε`, the shift is `(n - 1) δ` for the orders `3 ≤ n ≤
200`. For every exponent `Bs` and all small `ε`, for the trial fields which are limits of smooth
joined fields with localized norms at most `ε ^ (Bs + c + 2)`, the small parts have the size `ε ^
Bs`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

/-- The size `ε ^ (-c) (α + ε ^ (Bs + c + 2))` is at most `ε ^ Bs / 2` for small `ε`. -/
private theorem eventually_size_le (c Bs : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
    |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → 0 < 2 / ((p : ℝ) - 1) ∧
      ε⁻¹ ^ c * (2 / ((p : ℝ) - 1) + ε ^ (Bs + c + 2)) ≤ ε ^ Bs / 2 := by
  have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 4 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [eventually_joinedActual_rounding hℓ, eventually_rounded_radial_scale_le_pow hℓ (Bs + c + 2),
    self_mem_nhdsWithin, h4] with ε hround hpow hε₀ h4 p hp hpε
  have hε : 0 < ε := hε₀
  obtain ⟨hα₀, -, hr, -⟩ := hround p hp hpε
  refine ⟨hα₀, ?_⟩
  have h₁ : ε⁻¹ ^ c * ε ^ (Bs + c + 2) = ε ^ (Bs + 2) := by
    rw [show Bs + c + 2 = c + (Bs + 2) by ring, pow_add ε c, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne',
      one_pow, one_mul]
  have h₂ : ε ^ (Bs + 2) ≤ ε ^ Bs / 4 := by
    rw [pow_add, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε.le _)
    nlinarith only [hε, h4]
  calc ε⁻¹ ^ c * (2 / ((p : ℝ) - 1) + ε ^ (Bs + c + 2)) ≤ ε⁻¹ ^ c * (ε ^ (Bs + c + 2) + ε ^ (Bs + c + 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hpow _ hα₀ hr) le_rfl) (pow_nonneg (inv_nonneg.2 hε.le) _)
    _ = 2 * ε ^ (Bs + 2) := by rw [mul_add, h₁]; ring
    _ ≤ _ := by linarith only [h₂]

/-- (2.12) and Theorem 3(i), in the form in which the identity is used for the damping family. For
every `Bs` and all small `ε`, for every trial field `f` of class `C²` which is a limit of smooth
joined fields with localized norms of order `M + 8` at most `ε ^ (Bs + c + 2)`, for all dampings `0
< δ ≤ ε ^ (Bs + c + 2) / 200` and all orders `3 ≤ n ≤ 200`, the shifted operator with the shift `(n
- 1) δ` at the graph of `f` satisfies `ShiftedOperatorIdentity` with small parts of size `ε ^ Bs`,
for `κ > low`. The hypotheses on the base are those of
`exists_seedLinearized_shiftedOperatorIdentity`. -/
theorem exists_seedLinearized_shiftedOperatorIdentity_damping (M a : ℕ) (hM : 10 ≤ M) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ (Bs : ℕ) (ℓ Ω₀ : ℝ), 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (M + 3) a q A →
          (∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) →
          SeedTrialOpWaveBase (M + 2) a q A P₁ → ∀ (low : ℝ) (P : Cover → ℝ),
            1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K → SeedLinearizedRepresents q low P A →
            ∀ (i₀ : Option UnitSphere) (z : ℕ → q.fieldSpace) (f : Cell → ℝ),
              SeedLinearizedApprox q (M + 8) i₀ low (ε ^ (Bs + c + 2)) z f → ContDiff ℝ 2 f →
                ∀ δ ∈ Ioc 0 (ε ^ (Bs + c + 2) / 200), ∀ (n : Order) (r : ℕ),
                  q.ShiftedOperatorIdentity P₁ M r (ε ^ Bs) (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α
                    δ (((n.val - 1 : ℕ) : ℝ) * δ) stdBasis
                      (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f)) := by
  obtain ⟨c, h⟩ := exists_seedLinearized_shiftedOperatorIdentity M a hM ha
  refine ⟨c, fun Bs ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h ℓ Ω₀ hℓ, eventually_size_le c Bs hℓ, self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (Iio_mem_nhds one_pos) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1)] with ε h hsize hε₀ hε₁
    p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP low P hlow hlowK hrep i₀ z f hz hf δ hδ n r
  have hε' : 0 < ε := hε₀
  have hη : 0 < ε ^ (Bs + c + 2) := pow_pos hε' _
  have hn : ((n.val - 1 : ℕ) : ℝ) ≤ 200 := by
    exact_mod_cast (Nat.sub_le _ _).trans n.2.2
  have hδ₁ : |δ| ≤ ε ^ (Bs + c + 2) := by
    rw [abs_of_pos hδ.1]
    linarith only [hδ.2, hη]
  have hγ : |((n.val - 1 : ℕ) : ℝ) * δ| ≤ ε ^ (Bs + c + 2) := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.1.le)]
    refine (mul_le_mul hn hδ.2 hδ.1.le (by norm_num)).trans_eq ?_
    ring
  obtain ⟨E, T, θ, hE, hrest⟩ := h p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP low P hlow hlowK hrep i₀ _ hη
    (pow_le_pow_of_le_one hε'.le hε₁.le (by omega)) z f hz hf δ _ hδ₁ hγ r
  obtain ⟨hα₀, hle⟩ := hsize p hp hpε
  have hpos : 0 ≤ ε⁻¹ ^ c * (q.α + ε ^ (Bs + c + 2)) := by
    have := q.alpha_pos
    positivity
  refine ⟨E, T, θ, fun k => (hE k).of_le hpos ?_, hrest⟩
  rw [hα]
  refine hle.trans ?_
  linarith only [pow_pos hε' Bs]

/-- Theorem 3(ii), in the form in which it is used for the fixed points of the undamped equation of
the seed. For every `Bl` and all small `ε`, for every trial field `f` of class `C²` which is a limit
of smooth joined fields with localized norms of order `57` at most `ε ^ (Bl + c + 2)`, and whose
glued base solves the undamped equation in the sense of `SeedLinearizedSolution`, the data
`LineExtensionData` of size `ε ^ Bl / 2` exist for every radius `S ≥ 0` less than that of the null
height `low` and every `R ≥ 1`. The other hypotheses are those of
`exists_seedLinearized_lineExtensionData`. -/
theorem exists_seedLinearized_lineExtensionData_pow (a : ℕ) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ (Bl : ℕ) (ℓ Ω₀ : ℝ), 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ → q.Ω.1 ≠ 0 →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection 52 a q A →
          (∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) →
          SeedTrialOpWaveBase 51 a q A P₁ →
          (∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) →
          ∀ (low : ℝ) (P : Cover → ℝ), 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K →
            SeedLinearizedRepresents q low P A → ∀ (i₀ : Option UnitSphere) (z : ℕ → q.fieldSpace) (f : Cell → ℝ),
              SeedLinearizedApprox q 57 i₀ low (ε ^ (Bl + c + 2)) z f → ContDiff ℝ 2 f →
                SeedLinearizedSolution q low g P f → ∀ (e : ℝ × ℝ) (S R : ℝ), 0 ≤ S →
                  S < levelRadius (q.α * q.L) low → 1 ≤ R → LineExtensionData q P₁ e q.α S R
                    (fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2))
                      (ε ^ Bl / 2) := by
  obtain ⟨c, h⟩ := exists_seedLinearized_lineExtensionData a ha
  refine ⟨c, fun Bl ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h ℓ Ω₀ hℓ, eventually_size_le c Bl hℓ, self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (Iio_mem_nhds one_pos) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1)] with ε h hsize hε₀ hε₁
    p hp hpε q hε hq hα hΩ hΩ₁ g hg A P₁ hA hA₀ hP hP' low P hlow hlowK hrep i₀ z f hz hf hsol e S R hS₀ hS hR
  have hε' : 0 < ε := hε₀
  refine h p hp hpε q hε hq hα hΩ hΩ₁ g hg A P₁ hA hA₀ hP hP' low P hlow hlowK hrep i₀ _ (pow_pos hε' _)
    (pow_le_pow_of_le_one hε'.le hε₁.le (by omega)) z f hz hf hsol e S R hS₀ hS hR _ ?_
  rw [hα]
  exact (hsize p hp hpε).2

end NLW
