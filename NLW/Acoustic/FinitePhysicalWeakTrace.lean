module

public import NLW.Acoustic.FiniteNonlinearTopOrder
import all NLW.Acoustic.FiniteNonlinearTopOrder
import NLW.Acoustic.ShiftedWordLimitAssembly

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "P" => fun N => Submodule.starProjection (shiftedAcousticTrial N)

theorem norm_word_le_of_finiteAcousticWordBound {J R : ℝ} {m : ℕ}
    {u d : H} {w : List Letter} (hw : w.length ≤ m)
    (hR : FiniteAcousticWordBound J m u R)
    (hd : HasShiftedAcousticTangentialWord J w u d) :
    ‖d‖ ≤ R := by
  obtain ⟨a, ha, hsum⟩ := hR
  rw [hd.unique (ha w hw)]
  have hsq : ‖a w‖ ^ 2 ≤ ∑ v ∈ graphWordsThrough Letter m, ‖a v‖ ^ 2 :=
    Finset.single_le_sum (f := fun v : List Letter => ‖a v‖ ^ 2)
      (fun v _ => sq_nonneg ‖a v‖) (mem_graphWordsThrough.mpr hw)
  calc
    ‖a w‖ = Real.sqrt (‖a w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ v ∈ graphWordsThrough Letter m, ‖a v‖ ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ ≤ R := hsum

private theorem finiteAcousticProjectedWord_eq_starProjection {J : ℝ}
    {w : List Letter} {u d : H} (N : ℕ)
    (hd : HasShiftedAcousticTangentialWord J w u d) :
    finiteAcousticProjectedWord J w N u = P N d := by
  simpa only [finiteAcousticProjectedWord, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using
    graphTangentialWord_shiftedAcoustic_initialTrace N hd

theorem tendsto_inner_finiteAcoustic_word_of_top_bound {ι : Type*} {l : Filter ι}
    {J R : ℝ} {m : ℕ} (u d : ι → H) (x y : H) (w : List Letter)
    (hw : w.length ≤ m) (hu : Tendsto u l (𝓝 x))
    (hR : ∀ᶠ i in l, FiniteAcousticWordBound J m (u i) R)
    (hd : ∀ᶠ i in l, HasShiftedAcousticTangentialWord J w (u i) (d i))
    (hy : HasShiftedAcousticTangentialWord J w x y) (z : H) :
    Tendsto (fun i => inner ℝ (d i) z) l (𝓝 (inner ℝ y z)) := by
  have hnorm : ∀ᶠ i in l, ‖d i‖ ≤ R := by
    filter_upwards [hR, hd] with i hRi hdi
    exact norm_word_le_of_finiteAcousticWordBound hw hRi hdi
  have hproj (N : ℕ) : Tendsto (fun i => P N (d i)) l (𝓝 (P N y)) := by
    have h := ((finiteAcousticProjectedWord J w N).continuous.tendsto x).comp hu
    rw [finiteAcousticProjectedWord_eq_starProjection N hy] at h
    refine h.congr' ?_
    filter_upwards [hd] with i hdi
    exact finiteAcousticProjectedWord_eq_starProjection N hdi
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let C : ℝ := |R| + ‖y‖ + 1
  let δ : ℝ := (ε / 3) / C
  have hC : 0 < C := by
    dsimp [C]
    linarith [abs_nonneg R, norm_nonneg y]
  have hRC : R ≤ C := by
    dsimp [C]
    linarith [le_abs_self R, norm_nonneg y]
  have hyC : ‖y‖ ≤ C := by
    dsimp [C]
    linarith [abs_nonneg R]
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  have hδ : 0 < δ := div_pos hthird hC
  have hmul : C * δ = ε / 3 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hC.ne'
  have hzproj : Tendsto (fun N : ℕ => P N z) atTop (𝓝 z) :=
    tendsto_shiftedAcousticTrial_starProjection z
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hzproj δ hδ)
  have hzN : ‖z - P N z‖ ≤ δ := by
    have h := hN N le_rfl
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  have herror (v : H) (hv : ‖v‖ ≤ C) : |inner ℝ v (z - P N z)| ≤ ε / 3 :=
    calc
      |inner ℝ v (z - P N z)| ≤ ‖v‖ * ‖z - P N z‖ := abs_real_inner_le_norm _ _
      _ ≤ C * δ := mul_le_mul hv hzN (norm_nonneg _) hC.le
      _ = ε / 3 := hmul
  have hinner :
      Tendsto (fun i => inner ℝ (P N (d i)) z) l (𝓝 (inner ℝ (P N y) z)) :=
    (hproj N).inner tendsto_const_nhds
  filter_upwards [hnorm, Metric.tendsto_nhds.1 hinner (ε / 3) hthird] with i hi hmid
  rw [Real.dist_eq] at hmid ⊢
  have hsplit :
      inner ℝ (d i) z - inner ℝ y z =
        inner ℝ (d i) (z - P N z) +
          (inner ℝ (P N (d i)) z - inner ℝ (P N y) z) -
          inner ℝ y (z - P N z) := by
    simp only [Submodule.inner_starProjection_left_eq_right, inner_sub_right]
    ring
  have htri (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| := by
    calc
      |a + b - c| ≤ |a + b| + |c| := by
        simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (a + b) (-c))
      _ ≤ |a| + |b| + |c| := add_le_add (abs_add_le a b) le_rfl
  rw [hsplit]
  refine (htri _ _ _).trans_lt ?_
  have hleft := herror (d i) (hi.trans hRC)
  have hright := herror y hyC
  linarith

end NLW
