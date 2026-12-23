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

private theorem finiteAcousticProjectedWord_eq_projection {J : ℝ}
    {w : List Letter} {u d : H} (N : ℕ)
    (hd : HasShiftedAcousticTangentialWord J w u d) :
    finiteAcousticProjectedWord J w N u = P N d := by
  simpa only [finiteAcousticProjectedWord, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using
    graphTangentialWord_shiftedAcoustic_initialTrace N hd

private theorem finiteAcousticWord_cutoff_tail {J R : ℝ} {m : ℕ}
    {u d : H} {w : List Letter} (hJ : J ≠ 0) (hw : w.length < m)
    (hR : FiniteAcousticWordBound J m u R)
    (hd : HasShiftedAcousticTangentialWord J w u d) (N : ℕ) :
    ‖d - P N d‖ ≤
      (max (2 * Real.pi)⁻¹ |J| * (Real.sqrt (Fintype.card Letter) * R)) /
        (N + 1 : ℝ) := by
  obtain ⟨a, ha, hsum⟩ := hR
  have hR₀ : 0 ≤ R := (Real.sqrt_nonneg _).trans hsum
  have hlen (j : Letter) : (j :: w).length ≤ m := by
    simpa only [List.length_cons] using Nat.succ_le_of_lt hw
  have hderiv (j : Letter) : HasShiftedAcousticTangentialDeriv J j d (a (j :: w)) := by
    obtain ⟨z, hz, hj⟩ := ha (j :: w) (hlen j)
    simpa only [hz.unique hd] using hj
  have hnorm (j : Letter) : ‖a (j :: w)‖ ≤ R := by
    have hsq : ‖a (j :: w)‖ ^ 2 ≤ ∑ v ∈ graphWordsThrough Letter m, ‖a v‖ ^ 2 :=
      Finset.single_le_sum (f := fun v : List Letter => ‖a v‖ ^ 2)
        (fun v _ => sq_nonneg ‖a v‖) (mem_graphWordsThrough.mpr (hlen j))
    calc
      ‖a (j :: w)‖ = Real.sqrt (‖a (j :: w)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ v ∈ graphWordsThrough Letter m, ‖a v‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ ≤ R := hsum
  exact norm_shifted_cutoff_tail_le hJ hR₀ N d (fun j => a (j :: w)) hderiv hnorm

theorem tendsto_finiteAcoustic_word_of_top_bound {ι : Type*} {l : Filter ι}
    {J R : ℝ} {m : ℕ} (hJ : J ≠ 0) (u d : ι → H) (x y : H)
    (w : List Letter) (hw : w.length < m) (hu : Tendsto u l (𝓝 x))
    (hR : ∀ᶠ i in l, FiniteAcousticWordBound J m (u i) R)
    (hd : ∀ᶠ i in l, HasShiftedAcousticTangentialWord J w (u i) (d i))
    (hy : HasShiftedAcousticTangentialWord J w x y) : Tendsto d l (𝓝 y) := by
  let C : ℝ := max (2 * Real.pi)⁻¹ |J| * (Real.sqrt (Fintype.card Letter) * R)
  have hlim : Tendsto (fun N : ℕ => C / (N + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat (f := fun n : ℕ => C / (n : ℝ)) 1).mpr
        (tendsto_const_div_atTop_nhds_zero_nat C)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 3 := div_pos hε (by norm_num)
  have hcut : ∀ᶠ N : ℕ in atTop, C / (N + 1 : ℝ) < ε / 3 :=
    hlim.eventually (gt_mem_nhds hδ)
  have hycut : ∀ᶠ N : ℕ in atTop, dist (P N y) y < ε / 3 :=
    Metric.tendsto_nhds.mp (tendsto_shiftedAcousticTrial_starProjection y) _ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcut.and hycut)
  obtain ⟨hNtail, hNy⟩ := hN N le_rfl
  have hproj : Tendsto (fun i => finiteAcousticProjectedWord J w N (u i)) l
      (𝓝 (finiteAcousticProjectedWord J w N x)) :=
    ((finiteAcousticProjectedWord J w N).continuous.tendsto x).comp hu
  have hmid := Metric.tendsto_nhds.mp hproj _ hδ
  filter_upwards [hR, hd, hmid] with i hi hdi hmi
  have hleft : dist (d i) (P N (d i)) < ε / 3 := by
    rw [dist_eq_norm]
    exact (finiteAcousticWord_cutoff_tail hJ hw hi hdi N).trans_lt hNtail
  have hmiddle : dist (P N (d i)) (P N y) < ε / 3 := by
    simpa only [finiteAcousticProjectedWord_eq_projection N hdi,
      finiteAcousticProjectedWord_eq_projection N hy] using hmi
  calc
    dist (d i) y ≤ dist (d i) (P N (d i)) + dist (P N (d i)) y :=
      dist_triangle _ _ _
    _ ≤ dist (d i) (P N (d i)) + (dist (P N (d i)) (P N y) + dist (P N y) y) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hleft (add_lt_add hmiddle hNy)
    _ = ε := by ring

end NLW
