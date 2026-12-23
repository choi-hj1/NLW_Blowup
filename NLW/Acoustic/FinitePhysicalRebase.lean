module

public import NLW.Acoustic.FinitePhysicalTimeAgreement

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem FiniteAcousticLocalEvolution.rebase
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s d : ℝ} {Ω : ℝ × ℝ} {k : ℕ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (has : a ≤ s) (_hsd : s ≤ d) (hdb : d ≤ b) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B s d c k (G [] s) G V := by
  have hsub : Icc s d ⊆ Icc a b := fun _ ht =>
    ⟨has.trans ht.1, ht.2.trans hdb⟩
  unfold FiniteAcousticLocalEvolution at h ⊢
  rcases h with ⟨_, hV, hG, hflow, hevol⟩
  refine ⟨rfl, hV.mono hsub, fun w hw => (hG w hw).mono hsub, ?_, ?_⟩
  · intro t ht
    exact hflow t (hsub ht)
  · intro t ht
    obtain ⟨hderiv, hpoint⟩ := hevol t (hsub ht)
    exact ⟨hderiv.mono hsub, hpoint⟩

theorem continuousWithinAt_of_finiteAcoustic_restart
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {s b d c₁ c₂ : ℝ} (hb : s < b) (hd : s < d) (hc : 0 < c₁)
    {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {g : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)}
    {V₁ V₂ : ℝ → C(X, Vec)}
    (hcur : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B s b c₁ k g G₁ V₁)
    (hnew : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B s d c₂ k g G₂ V₂)
    {m : ℕ} {y y' : ℝ → List Letter → H}
    (hy : ∀ t ∈ Icc s b, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G₁ [] t)) (y t w))
    (hy' : ∀ t ∈ Icc s d, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G₂ [] t)) (y' t w))
    (hcont : ∀ w : List Letter, w.length ≤ m →
      ContinuousWithinAt (fun t => y' t w) (Icc s d) s) :
    ∀ w : List Letter, w.length ≤ m →
      ContinuousWithinAt (fun t => y t w) (Icc s b) s := by
  have hmin : s < min b d := lt_min hb hd
  have hstate : EqOn (G₁ []) (G₂ []) (Icc s (min b d)) :=
    (FiniteAcousticLocalEvolution.agree_initial mode hε α ℓ δ γ J Ω
      hmin hc hk F hF hB hcur hnew).1 [] (Nat.zero_le k)
  have hsub₁ : Icc s (min b d) ⊆ Icc s b := fun _ ht =>
    ⟨ht.1, ht.2.trans (min_le_left b d)⟩
  have hsub₂ : Icc s (min b d) ⊆ Icc s d := fun _ ht =>
    ⟨ht.1, ht.2.trans (min_le_right b d)⟩
  have hs : s ∈ Icc s (min b d) := ⟨le_rfl, hmin.le⟩
  have hnear : Icc s (min b d) ∈ 𝓝[Icc s b] s := by
    have hwithin : Icc s b ∈ 𝓝[Icc s b] s := self_mem_nhdsWithin
    have hupper : Iio (min b d) ∈ 𝓝[Icc s b] s :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hmin)
    filter_upwards [hwithin, hupper] with t ht hlt
    exact ⟨ht.1, (show t < min b d from hlt).le⟩
  intro w hw
  have hword : EqOn (fun t => y t w) (fun t => y' t w) (Icc s (min b d)) := by
    intro t ht
    have h₁ := hy t (hsub₁ ht) w hw
    have h₂ := hy' t (hsub₂ ht) w hw
    rw [← hstate ht] at h₂
    exact HasShiftedAcousticTangentialWord.unique h₁ h₂
  have hlocal : ContinuousWithinAt (fun t => y t w) (Icc s (min b d)) s :=
    ((hcont w hw).mono hsub₂).congr hword (hword hs)
  exact hlocal.mono_of_mem_nhdsWithin hnear

end NLW
