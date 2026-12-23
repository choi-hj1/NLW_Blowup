module

public import NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearGluing
import NLW.Acoustic.FiniteNonlinearUniqueness
import NLW.Acoustic.FiniteNonlinearOverlap

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem FiniteAcousticLocalEvolution.shorten
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c d : ℝ} {Ω : ℝ × ℝ} {k : ℕ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hd : d ≤ b) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a d c k g G V :=
  localEvolution_restrict h hd

theorem FiniteAcousticLocalEvolution.agree_initial
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {a b₁ b₂ c₁ c₂ : ℝ} (hab : a < min b₁ b₂) (hc : 0 < c₁)
    {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {g : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)}
    {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b₁ c₁ k g G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b₂ c₂ k g G₂ V₂) :
    (∀ w : List Letter, w.length ≤ k → EqOn (G₁ w) (G₂ w) (Icc a (min b₁ b₂))) ∧
      EqOn V₁ V₂ (Icc a (min b₁ b₂)) := by
  have hL := FiniteAcousticLocalEvolution.shorten h₁ (min_le_left b₁ b₂)
  have hR := FiniteAcousticLocalEvolution.shorten h₂ (min_le_right b₁ b₂)
  have hBreg := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B F hF hB
  have hnil : ([] : List Letter).length < k := hk
  have he : EqOn (G₁ []) (G₂ []) (Icc a (min b₁ b₂)) :=
    finite_acoustic_nonlinear_eqOn_of_same_initial mode hε α ℓ δ γ Ω
      (J := J) hab.le hc hBreg (Bx := Bx)
      (fun j => (hBxc j).continuousOn) (fun t _ j => hBx t j)
      (u := G₁ []) (v := G₂ []) (ut := V₁) (vt := V₂)
      (ux := fun j => G₁ [j]) (vx := fun j => G₂ [j])
      hL.2.1 hR.2.1
      (fun j => hL.2.2.1 [j] hk) (fun j => hR.2.2.1 [j] hk)
      (fun t ht => (hL.2.2.2.2 t ht).1) (fun t ht => (hR.2.2.2.2 t ht).1)
      (by
        intro t ht j
        simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
          hL.2.2.2.1 t ht [] hnil j 0)
      (by
        intro t ht j
        simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
          hR.2.2.2.1 t ht [] hnil j 0)
      (fun t ht x => ((hL.2.2.2.2 t ht).2 x).1)
      (fun t ht x => ((hR.2.2.2.2 t ht).2 x).1)
      (fun t ht x => ((hL.2.2.2.2 t ht).2 x).2.1)
      (fun t ht x => ((hL.2.2.2.2 t ht).2 x).2.2)
      (fun t ht x => ((hR.2.2.2.2 t ht).2 x).2.2)
      (hL.1.trans hR.1.symm)
  have hePoint (t : ℝ) (ht : t ∈ Icc a (min b₁ b₂)) (x : X) :
      G₁ [] t x = G₂ [] t x :=
    congrArg (fun f : C(X, Vec) => f x) (he ht)
  constructor
  · intro w hw t ht
    apply ContinuousMap.ext
    intro x
    exact acousticPatch_wordAgreement hL hR (U := univ) isOpen_univ
      (fun s hs y _ => hePoint s hs y) w hw t ht x (mem_univ x.2)
  · intro t ht
    apply ContinuousMap.ext
    intro x
    exact acousticPatch_velocityAgreement hab hL hR
      (x := x) (fun s hs => hePoint s hs x) t ht

end NLW
