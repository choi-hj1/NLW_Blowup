module

public import NLW.Acoustic.FinitePhysicalTraceComparison
public import NLW.Acoustic.FinitePhysicalStrongTrace

public section

namespace NLW

open Filter MeasureTheory
open scoped BigOperators Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem tendsto_finiteAcoustic_continuous_word_of_top_bound
    {ι : Type*} {l : Filter ι} {J R : ℝ} {m : ℕ}
    (hJ : 4 ≤ J) (u : ι → H) (x : H)
    (g : ι → C(X, Fin 6 → ℝ)) (f : C(X, Fin 6 → ℝ))
    (w : List Letter) (hw : w.length + 4 < m)
    (hu : Tendsto u l (𝓝 x))
    (hR : ∀ᶠ i in l, FiniteAcousticWordBound J m (u i) R)
    (hx : FiniteAcousticWordBound J m x R)
    (hd : ∀ᶠ i in l,
      HasShiftedAcousticTangentialWord J w (u i) (shiftedAcousticArrayToL2 (g i)))
    (hy : HasShiftedAcousticTangentialWord J w x (shiftedAcousticArrayToL2 f)) :
    Tendsto g l (𝓝 f) := by
  classical
  have hex (v : H) (hv : FiniteAcousticWordBound J m v R) :
      ∃ a : List Letter → H, ∀ s : List Letter, s.length ≤ m →
        HasShiftedAcousticTangentialWord J s v (a s) := by
    rcases hv with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hex x hx
  let a : ι → List Letter → H := fun i =>
    if h : ∃ c : List Letter → H, ∀ s : List Letter, s.length ≤ m →
        HasShiftedAcousticTangentialWord J s (u i) (c s)
    then h.choose else 0
  let d : ι → List Letter → H := fun i s =>
    if s.length < m then a i s else 0
  let e : List Letter → H := fun s =>
    if s.length < m then b s else 0
  have hD : ∀ᶠ i in l, ∀ s : List Letter, s.length < m →
      HasShiftedAcousticTangentialWord J s (u i) (d i s) :=
    hR.mono fun i hi s hs => by
      have he := hex (u i) hi
      simpa only [d, a, ite_eq_left hs, dite_eq_left he] using he.choose_spec s hs.le
  have hE (s : List Letter) (hs : s.length < m) :
      HasShiftedAcousticTangentialWord J s x (e s) := by
    simpa only [e, ite_eq_left hs] using hb s hs.le
  have hJ0 : J ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hJ)
  have hlim (s : List Letter) : Tendsto (fun i => d i s) l (𝓝 (e s)) := by
    by_cases hs : s.length < m
    · exact tendsto_finiteAcoustic_word_of_top_bound hJ0 u (fun i => d i s)
        x (e s) s hs hu hR (hD.mono fun _ hi => hi s hs) (hE s hs)
    · simpa only [d, e, ite_eq_right hs] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : H)) l (𝓝 (0 : H)))
  have hterm (s : List Letter) :
      Tendsto (fun i => ‖d i s - e s‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    have hdiff : Tendsto (fun i => d i s - e s) l (𝓝 (e s - e s)) :=
      (hlim s).sub tendsto_const_nhds
    simpa using hdiff.norm.pow 2
  have hsum :
      Tendsto (fun i => ∑ r ∈ graphWordsThrough Letter 4,
        ‖d i (r ++ w) - e (r ++ w)‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (graphWordsThrough Letter 4) (fun r _ => hterm (r ++ w)))
  have hsqrt :
      Tendsto (fun i => Real.sqrt (∑ r ∈ graphWordsThrough Letter 4,
        ‖d i (r ++ w) - e (r ++ w)‖ ^ 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsum)
  let K : ℝ := 536 * Real.sqrt (4 * Real.pi * J ^ 2)
  have hupper :
      Tendsto (fun i => K * Real.sqrt (∑ r ∈ graphWordsThrough Letter 4,
        ‖d i (r ++ w) - e (r ++ w)‖ ^ 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => K) l (𝓝 K)).mul hsqrt
  have hlen (r : List Letter) (hr : r.length ≤ 4) : (r ++ w).length < m := by
    rw [List.length_append]
    omega
  have hle : ∀ᶠ i in l, ‖g i - f‖ ≤ K * Real.sqrt
      (∑ r ∈ graphWordsThrough Letter 4, ‖d i (r ++ w) - e (r ++ w)‖ ^ 2) := by
    filter_upwards [hd, hD] with i hdi hDi
    exact norm_sub_finiteAcoustic_word_le hJ (u i) x (d i) e w (g i) f hdi hy
      (fun r hr => hDi (r ++ w) (hlen r hr))
      (fun r hr => hE (r ++ w) (hlen r hr))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun i => norm_nonneg (g i - f)) hle hupper

end NLW
