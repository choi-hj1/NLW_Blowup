module

public import NLW.Acoustic.FinitePhysicalExtension
public import NLW.Acoustic.FinitePhysicalCommonBounds
public import NLW.Acoustic.FinitePhysicalCofinalEvolution
public import NLW.Acoustic.FinitePhysicalAttainment

public section

namespace NLW

open Filter Set
open scoped BigOperators ContDiff Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcousticNonlinearEvolution_of_apriori
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (a : ℝ) (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    {c : ℝ} (hc : 0 < c) {D : ℝ} (haD : a < D) (R : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hInitial : ∀ x : X, (B a x, g x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hApriori : ∀ t : ℝ, a < t → t ≤ D →
      ∀ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4)
          (m - 5) g G V →
        (∃ S : ℝ, ∀ r ∈ Icc a t,
          FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) S) →
        ∀ r ∈ Icc a t,
          FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) R ∧
          ∀ x : X, (B r x, G [] r x) ∈ K) :
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D c (m - 5) g G V ∧
      ∀ r ∈ Icc a D,
        FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) R ∧
        ∀ x : X, (B r x, G [] r x) ∈ K := by
  have hc4 : 0 < c / 4 := div_pos hc (by norm_num)
  have hk : 1 ≤ m - 5 :=
    Nat.le_sub_of_add_le (show 1 + 5 ≤ m from le_trans (by decide) hm)
  let P (t : ℝ) : Prop :=
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4)
        (m - 5) g G V ∧
      ∃ S : ℝ, ∀ r ∈ Icc a t,
        FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) S
  have hinit : ∃ t, a < t ∧ P t := by
    obtain ⟨T, hT, S, _, G, V, _, hEvolution, _, hS⟩ :=
      exists_finiteAcousticNonlinearLocalRestart_topOrder m hm mode hε
        α ℓ δ γ Ω hJ B F hF hB a g hg
        (fun x => hKU (hInitial x)) hc
        (fun x z => hMass (B a x, g x) (hInitial x) z)
    exact ⟨a + T, lt_add_of_pos_right a hT, G, V, hEvolution, S, hS⟩
  have hshort : ∀ s t, a < s → s ≤ t → P t → P s := by
    intro s t _ hst ht
    obtain ⟨G, V, hEvolution, S, hS⟩ := ht
    refine ⟨G, V, hEvolution.shorten hst, S, ?_⟩
    intro r hr
    exact hS r ⟨hr.1, le_trans hr.2 hst⟩
  have hext : ∀ b, a < b → b ≤ D → (∀ t ∈ Ioo a b, P t) →
      ∃ d, b < d ∧ P d := by
    intro b hab hbD hP
    obtain ⟨G, V, hL⟩ :=
      exists_finiteAcousticLocalEvolution_Ico mode hε α ℓ δ γ J Ω hab hc4 hk
        F hF hB (g := g) (fun u hu => by
          obtain ⟨Gu, Vu, huEvolution, _⟩ := hP u hu
          exact ⟨Gu, Vu, huEvolution⟩)
    obtain ⟨hEvolution, hR, hPoint⟩ :=
      finiteAcousticLocalEvolution_common_bounds mode hε α ℓ δ γ J Ω hab hc hk
        F hF hB hL (fun u hu => by
          obtain ⟨Gu, Vu, huEvolution, huS⟩ := hP u hu
          exact ⟨Gu, Vu, huEvolution,
            hApriori u hu.1 (le_trans (le_of_lt hu.2) hbD) Gu Vu huEvolution huS⟩)
        hMass
    obtain ⟨d, hbd, S, _, Gext, Vext, hExt, _, hS⟩ :=
      exists_finiteAcousticNonlinearExtension_of_topOrder m hm mode hε
        α ℓ δ γ Ω hJ B F hF hB hab hc g G V hEvolution hR hK hKU hPoint hMass
    exact ⟨d, hbd, Gext, Vext, hExt, S, hS⟩
  have hPD : P D := exists_at_horizon_of_strict_extension haD hinit hshort hext
  obtain ⟨G, V, hEvolution, hS⟩ := hPD
  have hBounds := hApriori D haD le_rfl G V hEvolution hS
  exact ⟨G, V, hEvolution.mass_of_compact_range (fun r hr => (hBounds r hr).2) hMass,
    hBounds⟩

end NLW
