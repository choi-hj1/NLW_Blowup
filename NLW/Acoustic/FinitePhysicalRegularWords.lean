module

public import NLW.Acoustic.FinitePhysicalRightContinuity
public import NLW.Acoustic.FinitePhysicalStrongTrace

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem FiniteAcousticLocalEvolution.exists_regular_words
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c Q : ℝ} {Ω : ℝ × ℝ} (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {m : ℕ} (hm : 10 ≤ m)
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hcur : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hc : 0 < c)
    (hword : ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) Q) :
    ∃ y : ℝ → List Letter → H,
      (∀ t ∈ Icc a b,
        (∀ w : List Letter, w.length ≤ m →
          HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) ∧
        √(∑ w ∈ graphWordsThrough Letter m, ‖y t w‖ ^ 2) ≤ Q) ∧
      (∀ w : List Letter, w.length < m → ContinuousOn (fun t => y t w) (Icc a b)) ∧
      ∀ t ∈ Ico a b, ∀ w : List Letter, w.length ≤ m →
        ContinuousWithinAt (fun s => y s w) (Icc t b) t := by
  classical
  have hchoose : ∀ t : ℝ, ∃ d : List Letter → H, t ∈ Icc a b →
      (∀ w : List Letter, w.length ≤ m →
        HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (d w)) ∧
      √(∑ w ∈ graphWordsThrough Letter m, ‖d w‖ ^ 2) ≤ Q := by
    intro t
    by_cases ht : t ∈ Icc a b
    · obtain ⟨d, hd⟩ := hword t ht
      exact ⟨d, fun _ => hd⟩
    · exact ⟨fun _ => 0, fun ht' => (ht ht').elim⟩
  choose y hy using hchoose
  refine ⟨y, hy, ?_, ?_⟩
  · intro w hw t ht
    have hJ0 : J ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hJ)
    have hG : ContinuousOn (fun r : ℝ => shiftedAcousticArrayToL2 (G [] r)) (Icc a b) :=
      shiftedAcousticArrayToL2.continuous.comp_continuousOn
        (hcur.2.2.1 [] (Nat.zero_le _))
    have hmem : ∀ᶠ r in 𝓝[Icc a b] t, r ∈ Icc a b := self_mem_nhdsWithin
    exact tendsto_finiteAcoustic_word_of_top_bound hJ0
      (fun r => shiftedAcousticArrayToL2 (G [] r)) (fun r => y r w)
      (shiftedAcousticArrayToL2 (G [] t)) (y t w) w hw (hG t ht)
      (hmem.mono fun r hr => hword r hr)
      (hmem.mono fun r hr => (hy r hr).1 w hw.le)
      ((hy t ht).1 w hw.le)
  · intro t ht
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    exact FiniteAcousticLocalEvolution.continuousWithinAt_right_words
      (y := y) hJ F hF hB hm hcur hc ht (hword t ht') (fun r hr => (hy r hr).1)

end NLW
