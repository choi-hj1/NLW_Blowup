module

public import NLW.Acoustic.FinitePhysicalTimeAgreement
public import NLW.Acoustic.FinitePhysicalTimeCongruence

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcousticLocalEvolution_Ico
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {g : C(X, Vec)}
    (h : ∀ u ∈ Ioo a b, ∃ G V,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a u c k g G V) :
    ∃ G V, ∀ t ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t c k g G V := by
  classical
  choose G₀ V₀ h₀ using (fun u : Ioo a b => h u.1 u.2)
  have hcofinal (s : ℝ) (hs : s ∈ Ico a b) : ∃ u : Ioo a b, s < u.1 := by
    obtain ⟨v, hv, hvb⟩ := exists_between (max_lt hab hs.2)
    exact ⟨⟨v, lt_of_le_of_lt (le_max_left a s) hv, hvb⟩,
      lt_of_le_of_lt (le_max_right a s) hv⟩
  let u (s : ℝ) (hs : s ∈ Ico a b) : Ioo a b := Classical.choose (hcofinal s hs)
  have hu (s : ℝ) (hs : s ∈ Ico a b) : s < (u s hs).1 :=
    Classical.choose_spec (hcofinal s hs)
  let G (w : List Letter) (s : ℝ) : C(X, Vec) :=
    dite (s ∈ Ico a b) (fun hs => G₀ (u s hs) w s) (fun _ => 0)
  let V (s : ℝ) : C(X, Vec) :=
    dite (s ∈ Ico a b) (fun hs => V₀ (u s hs) s) (fun _ => 0)
  refine ⟨G, V, ?_⟩
  intro t ht
  have hsI (s : ℝ) (hs : s ∈ Icc a t) : s ∈ Ico a b :=
    ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hagree (s : ℝ) (hs : s ∈ Icc a t) :
      (∀ w : List Letter, w.length ≤ k →
        G₀ (u t ht) w s = G₀ (u s (hsI s hs)) w s) ∧
      V₀ (u t ht) s = V₀ (u s (hsI s hs)) s := by
    have hmin : a < min (u t ht).1 (u s (hsI s hs)).1 :=
      lt_min (u t ht).2.1 (u s (hsI s hs)).2.1
    have hsmin : s ∈ Icc a (min (u t ht).1 (u s (hsI s hs)).1) :=
      ⟨hs.1, le_min (le_trans hs.2 (le_of_lt (hu t ht)))
        (le_of_lt (hu s (hsI s hs)))⟩
    have he := FiniteAcousticLocalEvolution.agree_initial
      mode hε α ℓ δ γ J Ω hmin hc hk F hF hB
      (h₀ (u t ht)) (h₀ (u s (hsI s hs)))
    exact ⟨fun w hw => he.1 w hw hsmin, he.2 hsmin⟩
  have hshort := (h₀ (u t ht)).shorten (le_of_lt (hu t ht))
  refine hshort.congr_time ht.1 hk ?_ ?_
  · intro w hw s hs
    calc
      G₀ (u t ht) w s = G₀ (u s (hsI s hs)) w s := (hagree s hs).1 w hw
      _ = G w s := by simp only [G, dite_eq_left (hsI s hs)]
  · intro s hs
    calc
      V₀ (u t ht) s = V₀ (u s (hsI s hs)) s := (hagree s hs).2
      _ = V s := by simp only [V, dite_eq_left (hsI s hs)]

end NLW
