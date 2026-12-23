module

public import NLW.Acoustic.FinitePhysicalWordEmbedding
public import NLW.Acoustic.FinitePhysicalUniformVelocity
import NLW.Acoustic.FiniteNonlinearTopOrder

public section

namespace NLW

open Filter Set
open scoped BigOperators ContDiff Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcousticNonlinearEndpointRestart_of_evolution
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
    ∃ g' : C(X, Fin 6 → ℝ), Tendsto (G []) (𝓝[<] b) (𝓝 g') ∧
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g') R ∧
      ∃ T > (0 : ℝ), ∃ R' > (0 : ℝ),
        ∃ (G' : List Letter → ℝ → C(X, Fin 6 → ℝ))
          (V' : ℝ → C(X, Fin 6 → ℝ)) (M : ℝ≥0),
          FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B b (b + T) (c / 4)
            (m - 5) g' G' V' ∧
          LipschitzOnWith M (G' []) (Icc b (b + T)) ∧
          ∀ t ∈ Icc b (b + T),
            FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G' [] t)) R' := by
  let L : ℝ := (536 * √(4 * Real.pi * J ^ 2)) * R
  obtain ⟨M, hM, hVelocity⟩ :=
    exists_finiteAcousticLocalEvolution_velocity_uniformBound
      mode hε α ℓ δ γ J Ω hc hK hKU hMass L
  let M₀ : ℝ≥0 := ⟨M, hM⟩
  have hFive : 5 ≤ m - 5 := Nat.le_sub_of_add_le hm
  have hLcc : ∀ t ∈ Ico a b, LipschitzOnWith M₀ (G []) (Icc a t) := by
    intro t ht
    have hLocal := hEvolution t ht
    apply (convex_Icc a t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := V)
    · intro s hs
      have hLocal' := hLocal
      unfold FiniteAcousticLocalEvolution at hLocal'
      exact (hLocal'.2.2.2.2 s hs).1
    · intro s hs
      have hs' : s ∈ Ico a b := ⟨hs.1, hs.2.trans_lt ht.2⟩
      change ‖V s‖ ≤ M
      apply (ContinuousMap.norm_le (V s) hM).2
      intro x
      apply hVelocity B a t (m - 5) g G V hLocal s hs x (hPoint s hs' x)
      intro j
      have hwk : ([j] : List Letter).length + 4 ≤ m - 5 := hFive
      have hwm : ([j] : List Letter).length + 4 ≤ m :=
        (show 5 ≤ 10 by decide).trans hm
      exact (ContinuousMap.norm_coe_le_norm (G [j] s) x).trans
        (hLocal.norm_word_le_of_finiteAcousticWordBound hs [j] hwk hwm (hR s hs') hJ)
  have hL : LipschitzOnWith M₀ (G []) (Ico a b) := by
    intro s hs r hr
    have ht : max s r ∈ Ico a b :=
      ⟨hs.1.trans (le_max_left s r), max_lt hs.2 hr.2⟩
    have hs' : s ∈ Icc a (max s r) := ⟨hs.1, le_max_left s r⟩
    have hr' : r ∈ Icc a (max s r) := ⟨hr.1, le_max_right s r⟩
    exact hLcc (max s r) ht hs' hr'
  exact exists_finiteAcousticNonlinearEndpointRestart_topOrder
    m hm mode hε α ℓ δ γ Ω hJ B F hF hB hab hc (G []) hL hR hK hKU hPoint hMass

end NLW
