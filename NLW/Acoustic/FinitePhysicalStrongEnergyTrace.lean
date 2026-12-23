module

public import NLW.Acoustic.FinitePhysicalWeakTrace
public import NLW.Acoustic.FinitePhysicalStrongMassLimit

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem tendsto_finiteAcoustic_word_of_energy_bound
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {J R c : ℝ} {m : ℕ}
    {u : ι → H} {x : H} {d : ι → List Letter → H} {y : List Letter → H}
    {A : ι → H →L[ℝ] H} {B : H →L[ℝ] H} {L : ι → ℝ}
    (hu : Tendsto u l (𝓝 x))
    (hR : ∀ᶠ i in l, FiniteAcousticWordBound J m (u i) R)
    (hd : ∀ w, w.length ≤ m →
      ∀ᶠ i in l, HasShiftedAcousticTangentialWord J w (u i) (d i w))
    (hy : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w x (y w))
    (hA : Tendsto A l (𝓝 B))
    (hsym : ∀ a b : H, inner ℝ a (B b) = inner ℝ b (B a))
    (hc : ∀ a : H, c * ‖a‖ ^ 2 ≤ inner ℝ a (B a))
    (hpos : 0 < c)
    (hcost : Tendsto L l
      (𝓝 (∑ w ∈ graphWordsThrough Letter m, inner ℝ (y w) (B (y w)))))
    (henergy : ∀ᶠ i in l,
      (∑ w ∈ graphWordsThrough Letter m, inner ℝ (d i w) (A i (d i w))) ≤ L i) :
    ∀ w, w.length ≤ m → Tendsto (fun i => d i w) l (𝓝 (y w)) := by
  classical
  have hweak : ∀ w ∈ (graphWordsThrough Letter m : Finset (List Letter)), ∀ z : H,
      Tendsto (fun i => inner ℝ (d i w) z) l (𝓝 (inner ℝ (y w) z)) := by
    intro w hw z
    have hlen := mem_graphWordsThrough.mp hw
    exact tendsto_inner_finiteAcoustic_word_of_top_bound
      u (fun i => d i w) x (y w) w hlen hu hR (hd w hlen) (hy w hlen) z
  have hfinite : ∀ s : Finset (List Letter),
      (∀ w ∈ s, ∀ᶠ i in l, ‖d i w‖ ≤ R) →
      ∀ᶠ i in l, ∀ w ∈ s, ‖d i w‖ ≤ R := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        exact Filter.Eventually.of_forall (by simp)
    | insert a s _ ih =>
        intro hs
        have ha := hs a (Finset.mem_insert_self a s)
        have ht := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
        filter_upwards [ha, ht] with i hai hti
        intro w hw
        rcases Finset.mem_insert.mp hw with h | h
        · subst w
          exact hai
        · exact hti w h
  have hbound : ∀ᶠ i in l, ∀ w ∈ (graphWordsThrough Letter m : Finset (List Letter)),
      ‖d i w‖ ≤ R := by
    apply hfinite
    intro w hw
    have hlen := mem_graphWordsThrough.mp hw
    filter_upwards [hR, hd w hlen] with i hiR hid
    exact norm_word_le_of_finiteAcousticWordBound hlen hiR hid
  intro w hw
  exact tendsto_of_finite_mass_limit (graphWordsThrough Letter m)
    hA hweak hbound hsym hc hcost henergy hpos le_rfl
    w (mem_graphWordsThrough.mpr hw)

end NLW
