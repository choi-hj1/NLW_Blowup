module

public import NLW.Acoustic.FinitePhysicalTimeAgreement
public import NLW.Acoustic.FinitePhysicalTimeCongruence
public import NLW.Acoustic.FiniteNonlinearTopOrder

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem finiteAcousticLocalEvolution_common_bounds
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {a b c : ℝ} (_hab : a < b) (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)}
    {V : ℝ → C(X, Vec)} {m : ℕ} {K : Set FiniteAcousticPoint} {R : ℝ}
    (hL : ∀ t ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4) k g G V)
    (hWitness : ∀ u ∈ Ioo a b,
      ∃ (G' : List Letter → ℝ → C(X, Vec)) (V' : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a u (c / 4) k g G' V' ∧
          ∀ r ∈ Icc a u,
            FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G' [] r)) R ∧
              ∀ x : X, (B r x, G' [] r x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    (∀ t ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t c k g G V) ∧
    (∀ t ∈ Ico a b,
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R) ∧
    (∀ t ∈ Ico a b, ∀ x : X, (B t x, G [] t x) ∈ K) := by
  have hc4 : 0 < c / 4 := div_pos hc (by norm_num)
  have hRange : ∀ t ∈ Ico a b, ∀ r ∈ Icc a t,
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) R ∧
        ∀ x : X, (B r x, G [] r x) ∈ K := by
    intro t ht
    -- Comparing at a later right endpoint also covers t = a.
    obtain ⟨s, hts, hsb⟩ := exists_between ht.2
    obtain ⟨u, hsu, hub⟩ := exists_between hsb
    have has : a < s := lt_of_le_of_lt ht.1 hts
    obtain ⟨G', V', hL', hBounds⟩ := hWitness u ⟨has.trans hsu, hub⟩
    have hmin : min s u = s := min_eq_left hsu.le
    have haMin : a < min s u := by
      rw [hmin]
      exact has
    have hAgree := FiniteAcousticLocalEvolution.agree_initial
      mode hε α ℓ δ γ J Ω haMin hc4 hk F hF hB
      (hL s ⟨has.le, hsb⟩) hL'
    have hNil := hAgree.1 [] (Nat.zero_le k)
    rw [hmin] at hNil
    intro r hr
    have hrs : r ≤ s := hr.2.trans hts.le
    have heq : G [] r = G' [] r := hNil ⟨hr.1, hrs⟩
    rw [heq]
    exact hBounds r ⟨hr.1, hrs.trans hsu.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (hL t ht).mass_of_compact_range
      (fun r hr => (hRange t ht r hr).2) hMass
  · intro t ht
    exact (hRange t ht t ⟨ht.1, le_rfl⟩).1
  · intro t ht
    exact (hRange t ht t ⟨ht.1, le_rfl⟩).2

end NLW
