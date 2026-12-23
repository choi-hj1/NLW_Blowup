module

public import NLW.Acoustic.FinitePhysicalChord
public import NLW.Acoustic.FinitePhysicalPropagation

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Local uniqueness inside the chord cap whose physical radius is `R - d t`.
The flux hypothesis is tested against phase-free covectors on the moving cap. -/
theorem finiteAcousticLocalEvolution_eq_on_shrinking_physical_cap_variableSpeed
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (hJ : 0 < J)
    {a b c₁ c₂ R R₀ : ℝ} (hab : a ≤ b) (hc : 0 < c₁)
    (hR : 0 < R) (hR₀ : (R / J) ^ 2 < R₀)
    (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k)
    {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)} (hB₁ : ContDiff ℝ 1 B₁)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j,
      HasDerivAt (fun s => (B₁ t).comp (flow J j s)) (Bx j t) 0)
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)}
    {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₁ a b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₂ a b c₂ k g₂ G₂ V₂)
    (hcompat : ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x < R₀ →
      (B₁ t x, G₂ [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₁ t x, G₂ [] t x) =
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₂ t x, G₂ [] t x))
    (d v : ℝ → ℝ) (hd_initial : d a = 0)
    (hd_range : ∀ t ∈ Icc a b, 0 ≤ d t ∧ d t ≤ R)
    (hd_deriv : ∀ t ∈ Icc a b, HasDerivAt d (v t) t)
    (hflux : ∀ t ∈ Ioo a b, ∀ x : X,
      let r := (R - d t) / J
      acousticChordSq pole x < r ^ 2 →
        ∀ ξ : Letter → ℝ, (∀ i, ξ (.inl i) = 0) →
          (∑ i : Fin 3, (ξ (.inr i)) ^ 2) ≤ (2 * r / J) ^ 2 →
          ∀ z : Vec,
            let Ct := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
              ((B₁ t).prodMk (G₁ [] t))
            0 ≤ z ⬝ᵥ (Matrix.of
              ((2 * r / J * v t) • Ct.1 x +
                ∑ j, ξ j • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) *ᵥ z))
    (hinit : ∀ x : X, acousticChordSq pole x < R₀ → g₁ x = g₂ x) :
    ∀ t ∈ Icc a b, ∀ x : X,
      acousticChordSq pole x < ((R - d t) / J) ^ 2 → G₁ [] t x = G₂ [] t x := by
  let r : ℝ → ℝ := fun t => (R - d t) / J
  let D : ℝ → ℝ := fun t => (R / J) ^ 2 - (r t) ^ 2
  let σ : ℝ → ℝ := fun t => 2 * r t / J * v t
  have hD_initial : D a = 0 := by
    simp [D, r, hd_initial]
  have hD_nonneg : ∀ t ∈ Icc a b, 0 ≤ D t := by
    intro t ht
    obtain ⟨hdt₀, hdtR⟩ := hd_range t ht
    have hr₀ : 0 ≤ r t := div_nonneg (sub_nonneg.mpr hdtR) hJ.le
    have hrR : r t ≤ R / J :=
      div_le_div_of_nonneg_right (sub_le_self R hdt₀) hJ.le
    exact sub_nonneg.mpr (pow_le_pow_left₀ hr₀ hrR 2)
  have hD_deriv : ∀ t ∈ Icc a b, HasDerivAt D (σ t) t := by
    intro t ht
    have hr' : HasDerivAt r (-v t / J) t := by
      simpa only [r, Pi.sub_apply, zero_sub] using!
        ((hasDerivAt_const t R).sub (hd_deriv t ht)).div_const J
    have hsq' : HasDerivAt (fun s => (r s) ^ 2)
        (2 * r t * (-v t / J)) t := by
      simpa [Pi.pow_apply] using! hr'.pow 2
    have hσ : 0 - 2 * r t * (-v t / J) = σ t := by
      dsimp only [σ]
      ring
    rw [← hσ]
    exact (hasDerivAt_const t ((R / J) ^ 2)).sub hsq'
  have hcap (t : ℝ) (x : X) :
      acousticChordSq pole x + D t < (R / J) ^ 2 ↔
        acousticChordSq pole x < (r t) ^ 2 := by
    dsimp only [D]
    rw [← lt_sub_iff_add_lt, sub_sub_cancel]
  obtain ⟨q, hqc, hq, hqsharp⟩ := exists_acousticChordSq_flow_derivative_sharp pole J
  have hspeed : ∀ t ∈ Ioo a b, ∀ x : X,
      acousticChordSq pole x + D t < (R / J) ^ 2 → ∀ z : Vec,
        let Ct := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
          ((B₁ t).prodMk (G₁ [] t))
        0 ≤ z ⬝ᵥ (Matrix.of
          (σ t • Ct.1 x + ∑ j, q j 0 x • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) *ᵥ z) := by
    intro t ht x hx z
    have hx' := (hcap t x).mp hx
    have hchord :
        acousticChordSq pole x * (4 - acousticChordSq pole x) ≤ 4 * (r t) ^ 2 := by
      calc
        acousticChordSq pole x * (4 - acousticChordSq pole x) =
            4 * acousticChordSq pole x - (acousticChordSq pole x) ^ 2 := by ring
        _ ≤ 4 * acousticChordSq pole x := sub_le_self _ (sq_nonneg _)
        _ ≤ 4 * (r t) ^ 2 := mul_le_mul_of_nonneg_left hx'.le (by norm_num)
    have hqbound : (∑ i : Fin 3, (q (.inr i) 0 x) ^ 2) ≤ (2 * r t / J) ^ 2 := by
      calc
        (∑ i : Fin 3, (q (.inr i) 0 x) ^ 2) =
            J⁻¹ ^ 2 * acousticChordSq pole x * (4 - acousticChordSq pole x) :=
          (hqsharp x).2.2
        _ = J⁻¹ ^ 2 * (acousticChordSq pole x * (4 - acousticChordSq pole x)) :=
          mul_assoc _ _ _
        _ ≤ J⁻¹ ^ 2 * (4 * (r t) ^ 2) :=
          mul_le_mul_of_nonneg_left hchord (sq_nonneg _)
        _ = (2 * r t / J) ^ 2 := by
          rw [div_eq_mul_inv]
          ring
    exact hflux t ht x hx' (fun j => q j 0 x) (hqsharp x).1 hqbound z
  intro t ht x hx
  exact finiteAcousticLocalEvolution_eq_on_shrinking_cap_variableSpeed
    mode hε α ℓ δ γ J Ω hab hc hR₀ pole hk hB₁ hBxc hBx h₁ h₂ hcompat
    D σ hD_initial hD_nonneg hD_deriv q hqc hq hspeed hinit t ht x ((hcap t x).mpr hx)

end NLW
