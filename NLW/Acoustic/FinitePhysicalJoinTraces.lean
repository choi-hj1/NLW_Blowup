module

public import NLW.Acoustic.FinitePhysicalContinuousTrace
public import NLW.Acoustic.FinitePhysicalIntervalJoin
public import NLW.Acoustic.FiniteNonlinearLocalSolution

public section

namespace NLW

open Filter Set
open scoped Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

private theorem finiteAcoustic_Icc_mem_nhdsWithin_Ico
    {a b t u : ℝ} (htu : t < u) :
    Icc a u ∈ 𝓝[Ico a b] t := by
  have hIco : Ico a b ∈ 𝓝[Ico a b] t := self_mem_nhdsWithin
  have hIio : Iio u ∈ 𝓝[Ico a b] t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htu)
  exact Filter.mem_of_superset (inter_mem hIco hIio)
    (fun x hx => ⟨hx.1.1, le_of_lt hx.2⟩)

theorem hasDerivWithinAt_finiteAcoustic_Ico_of_subintervals
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Fin 6 → ℝ)} {G : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V : ℝ → C(X, Fin 6 → ℝ)}
    (hL : ∀ u ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a u c k g G V) :
    ∀ t ∈ Ico a b, HasDerivWithinAt (G []) (V t) (Ico a b) t := by
  intro t ht
  obtain ⟨u, htu, hub⟩ := exists_between ht.2
  have hu : u ∈ Ico a b := ⟨le_trans ht.1 (le_of_lt htu), hub⟩
  have htIcc : t ∈ Icc a u := ⟨ht.1, le_of_lt htu⟩
  have hderiv : HasDerivWithinAt (G []) (V t) (Icc a u) t :=
    ((hL u hu).2.2.2.2 t htIcc).1
  exact hderiv.mono_of_mem_nhdsWithin (finiteAcoustic_Icc_mem_nhdsWithin_Ico htu)

theorem continuousOn_finiteAcoustic_join_words
    {m : ℕ} {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b d c R : ℝ}
    {g g' : C(X, Fin 6 → ℝ)} {G G' : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V V' : ℝ → C(X, Fin 6 → ℝ)}
    (hab : a < b) (hbd : b < d) (hm : 10 ≤ m) (hJ : 4 ≤ J)
    (hL : ∀ t ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t c (m - 5) g G V)
    (hR : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B b d
      (c / 4) (m - 5) g' G' V')
    (hlim : Tendsto (G []) (𝓝[<] b) (𝓝 g'))
    (hg' : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g') R)
    (hbound : ∀ t ∈ Ico a b,
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R) :
    ∀ w : List Letter, w.length ≤ m - 5 →
      ContinuousOn (fun t => if t < b then G w t else G' w t) (Icc a d) := by
  intro w hw
  have hleft : ContinuousOn (G w) (Ico a b) := by
    intro t ht
    obtain ⟨u, htu, hub⟩ := exists_between ht.2
    have hu : u ∈ Ico a b := ⟨le_trans ht.1 (le_of_lt htu), hub⟩
    have htIcc : t ∈ Icc a u := ⟨ht.1, le_of_lt htu⟩
    have hcont : ContinuousWithinAt (G w) (Icc a u) t :=
      (hL u hu).2.2.1 w hw t htIcc
    exact hcont.mono_of_mem_nhdsWithin (finiteAcoustic_Icc_mem_nhdsWithin_Ico htu)
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := by
    have hIoi : Ioi a ∈ 𝓝[<] b :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)
    have hIio : Iio b ∈ 𝓝[<] b := self_mem_nhdsWithin
    exact Filter.mem_of_superset (inter_mem hIoi hIio)
      (fun t ht => ⟨le_of_lt ht.1, ht.2⟩)
  have hwtop : w.length + 4 < m := by
    calc
      w.length + 4 ≤ (m - 5) + 4 := Nat.add_le_add_right hw 4
      _ < (m - 5) + 5 := Nat.add_lt_add_left (by decide : 4 < 5) _
      _ = m := Nat.sub_add_cancel (le_trans (by decide : 5 ≤ 10) hm)
  have htoL2 : Continuous (fun f : C(X, Fin 6 → ℝ) => shiftedAcousticArrayToL2 f) := by
    exact shiftedAcousticArrayToL2.continuous
  have hlimL2 :
      Tendsto (fun t => shiftedAcousticArrayToL2 (G [] t)) (𝓝[<] b)
        (𝓝 (shiftedAcousticArrayToL2 g')) :=
    (htoL2.tendsto g').comp hlim
  have hdword : ∀ᶠ t in 𝓝[<] b,
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t))
        (shiftedAcousticArrayToL2 (G w t)) :=
    hnear.mono fun t ht =>
      (hL t ht).hasShiftedAcousticTangentialWord ⟨ht.1, le_rfl⟩ w hw
  have hbb : b ∈ Icc b d := ⟨le_rfl, le_of_lt hbd⟩
  have hyword := hR.hasShiftedAcousticTangentialWord hbb w hw
  rw [hR.1] at hyword
  have htrace : Tendsto (G w) (𝓝[<] b) (𝓝 (G' w b)) :=
    tendsto_finiteAcoustic_continuous_word_of_top_bound hJ
      (fun t => shiftedAcousticArrayToL2 (G [] t)) (shiftedAcousticArrayToL2 g')
      (G w) (G' w b) w hwtop hlimL2 (hnear.mono hbound) hg' hdword hyword
  exact continuousOn_join_Icc hab hbd hleft htrace (hR.2.2.1 w hw)

end NLW
