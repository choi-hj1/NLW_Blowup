module

public import NLW.Acoustic.FinitePhysicalJoinTraces
public import NLW.Acoustic.FinitePhysicalEvolutionJoin
public import NLW.Acoustic.FinitePhysicalContinuation

public section

namespace NLW

open Filter Set
open scoped BigOperators ContDiff Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcousticNonlinearExtension_of_topOrder
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {a b c R : ℝ} (hab : a < b) (hc : 0 < c)
    (g : C(X, Fin 6 → ℝ)) (G : List Letter → ℝ → C(X, Fin 6 → ℝ))
    (V : ℝ → C(X, Fin 6 → ℝ))
    (hEvolution : ∀ t ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t c (m - 5) g G V)
    (hR : ∀ t ∈ Ico a b,
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ t ∈ Ico a b, ∀ x : X, (B t x, G [] t x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ d : ℝ, b < d ∧ ∃ S : ℝ, 0 < S ∧
      ∃ (Gext : List Letter → ℝ → C(X, Fin 6 → ℝ)) (Vext : ℝ → C(X, Fin 6 → ℝ)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a d (c / 4)
          (m - 5) g Gext Vext ∧
        (∀ t ∈ Ico a b, (∀ w, Gext w t = G w t) ∧ Vext t = V t) ∧
        ∀ t ∈ Icc a d, FiniteAcousticWordBound J m
          (shiftedAcousticArrayToL2 (Gext [] t)) S := by
  obtain ⟨g', hlim, hg', T, hT, R', hR'pos, G', V', M, hRestart, hLip, hR'⟩ :=
    exists_finiteAcousticNonlinearEndpointRestart_of_evolution
      m hm mode hε α ℓ δ γ Ω hJ B F hF hB hab hc g G V hEvolution hR
      hK hKU hPoint hMass
  have hbd : b < b + T := lt_add_of_pos_right b hT
  have hk : 1 ≤ m - 5 := by omega
  have hBcontinuous : Continuous B :=
    (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.continuous
  have hcont :=
    continuousOn_finiteAcoustic_join_words hab hbd hm hJ hEvolution hRestart hlim hg' hR
  have hderiv := hasDerivWithinAt_finiteAcoustic_Ico_of_subintervals hEvolution
  have hJoined :=
    finiteAcousticLocalEvolution_join mode hε α ℓ δ γ J Ω B (m - 5) hk
      hab hbd hc hBcontinuous.continuousOn hEvolution hRestart hcont hderiv
  refine ⟨b + T, hbd, max R R', lt_of_lt_of_le hR'pos (le_max_right R R'),
    (fun w t => if t < b then G w t else G' w t),
    (fun t => if t < b then V t else V' t), hJoined, ?_, ?_⟩
  · intro t ht
    have htb : t < b := ht.2
    simp [htb]
  · intro t ht
    by_cases htb : t < b
    · obtain ⟨D, hD, hnorm⟩ := hR t ⟨ht.1, htb⟩
      have hbound : FiniteAcousticWordBound J m
          (shiftedAcousticArrayToL2 (G [] t)) (max R R') :=
        ⟨D, hD, le_trans hnorm (le_max_left R R')⟩
      simpa [htb] using hbound
    · obtain ⟨D, hD, hnorm⟩ := hR' t ⟨le_of_not_gt htb, ht.2⟩
      have hbound : FiniteAcousticWordBound J m
          (shiftedAcousticArrayToL2 (G' [] t)) (max R R') :=
        ⟨D, hD, le_trans hnorm (le_max_right R R')⟩
      simpa [htb] using hbound

end NLW
