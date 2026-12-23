module

public import NLW.Acoustic.FinitePhysicalStrongEnergyTrace

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem continuousWithinAt_finiteAcoustic_word_of_energy_growth
    {I : Set ℝ} {a J R c L : ℝ} {m : ℕ}
    {U : ℝ → H} {y : ℝ → List Letter → H} {M : ℝ → H →L[ℝ] H}
    (ha : a ∈ I)
    (hU : ContinuousWithinAt U I a)
    (hy : ∀ t ∈ I, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (U t) (y t w))
    (hR : ∀ t ∈ I, FiniteAcousticWordBound J m (U t) R)
    (hM : ContinuousWithinAt M I a)
    (hsym : ∀ v z : H, inner ℝ v (M a z) = inner ℝ z (M a v))
    (hc : ∀ v : H, c * ‖v‖ ^ 2 ≤ inner ℝ v (M a v))
    (hpos : 0 < c)
    (hgrowth :
      let E : ℝ → ℝ := fun t =>
        ∑ w ∈ graphWordsThrough Letter m, inner ℝ (y t w) (M t (y t w))
      ∀ t ∈ I, E t ≤ E a + L * (t - a)) :
    ∀ w : List Letter, w.length ≤ m → ContinuousWithinAt (fun t => y t w) I a := by
  let E : ℝ → ℝ := fun t =>
    ∑ w ∈ graphWordsThrough Letter m, inner ℝ (y t w) (M t (y t w))
  change ∀ t ∈ I, E t ≤ E a + L * (t - a) at hgrowth
  have : (𝓝[I] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ha)
  have hI : ∀ᶠ t in 𝓝[I] a, t ∈ I := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[I] a) (𝓝 a) :=
    continuous_id.continuousWithinAt
  have haConst : Tendsto (fun _ : ℝ => a) (𝓝[I] a) (𝓝 a) :=
    tendsto_const_nhds
  have hL : Tendsto (fun _ : ℝ => L) (𝓝[I] a) (𝓝 L) :=
    tendsto_const_nhds
  have hEa : Tendsto (fun _ : ℝ => E a) (𝓝[I] a) (𝓝 (E a)) :=
    tendsto_const_nhds
  have hcost : Tendsto (fun t => E a + L * (t - a)) (𝓝[I] a) (𝓝 (E a)) := by
    simpa only [sub_self, mul_zero, add_zero] using
      hEa.add (hL.mul (ht.sub haConst))
  intro w hw
  exact tendsto_finiteAcoustic_word_of_energy_bound
    (l := 𝓝[I] a) (u := U) (x := U a) (d := y) (y := y a)
    (A := M) (B := M a) (L := fun t => E a + L * (t - a))
    hU (hI.mono fun t htI => hR t htI)
    (fun v hv => hI.mono fun t htI => hy t htI v hv)
    (hy a ha) hM hsym hc hpos hcost
    (hI.mono fun t htI => hgrowth t htI) w hw

end NLW
