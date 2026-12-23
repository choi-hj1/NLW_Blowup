module

public import NLW.Acoustic.FiniteNonlinearTopOrder
public import NLW.Acoustic.FiniteTrialEmbedding
public import NLW.Acoustic.FiniteNonlinearTrace

public section

namespace NLW

open Filter MeasureTheory
open scoped BigOperators Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "W" => graphTangentialWord

private theorem hasShiftedAcousticTangentialWord_cancel_suffix
    {J : ℝ} (r : List Letter) {w : List Letter} {u x d : H}
    (hw : HasShiftedAcousticTangentialWord J w u x)
    (hr : HasShiftedAcousticTangentialWord J (r ++ w) u d) :
    HasShiftedAcousticTangentialWord J r x d := by
  induction r generalizing d with
  | nil =>
    exact hw.unique hr
  | cons i r ih =>
    obtain ⟨z, hz, hd⟩ := hr
    exact ⟨z, ih hz, hd⟩

theorem norm_sub_finiteAcoustic_word_le {J : ℝ} (hJ : 4 ≤ J)
    (u v : H) (du dv : List Letter → H) (w : List Letter)
    (g f : C(X, Fin 6 → ℝ))
    (hg : HasShiftedAcousticTangentialWord J w u (shiftedAcousticArrayToL2 g))
    (hf : HasShiftedAcousticTangentialWord J w v (shiftedAcousticArrayToL2 f))
    (hu : ∀ r : List Letter, r.length ≤ 4 →
      HasShiftedAcousticTangentialWord J (r ++ w) u (du (r ++ w)))
    (hv : ∀ r : List Letter, r.length ≤ 4 →
      HasShiftedAcousticTangentialWord J (r ++ w) v (dv (r ++ w))) :
    ‖g - f‖ ≤ (536 * Real.sqrt (4 * Real.pi * J ^ 2)) *
      Real.sqrt (∑ r ∈ graphWordsThrough Letter 4, ‖du (r ++ w) - dv (r ++ w)‖ ^ 2) := by
  have hgu (r : List Letter) (hr : r.length ≤ 4) :
      HasShiftedAcousticTangentialWord J r (shiftedAcousticArrayToL2 g) (du (r ++ w)) :=
    hasShiftedAcousticTangentialWord_cancel_suffix r hg (hu r hr)
  have hfv (r : List Letter) (hr : r.length ≤ 4) :
      HasShiftedAcousticTangentialWord J r (shiftedAcousticArrayToL2 f) (dv (r ++ w)) :=
    hasShiftedAcousticTangentialWord_cancel_suffix r hf (hv r hr)
  have hEmbed (N : ℕ) (z : shiftedAcousticTrial N) :
      ‖shiftedAcousticTrialArrayLift N z‖ ≤
        (536 * Real.sqrt (4 * Real.pi * J ^ 2)) * shiftedProjectedWordNorm J 4 z :=
    norm_shiftedAcousticTrialArrayLift_le hJ z
  have htg := tendsto_shiftedAcousticArrayLift_trace hEmbed g (fun r => du (r ++ w)) hgu
  have htf := tendsto_shiftedAcousticArrayLift_trace hEmbed f (fun r => dv (r ++ w)) hfv
  refine le_of_tendsto (htg.sub htf).norm (Eventually.of_forall ?_)
  intro N
  let zg := (shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g)
  let zf := (shiftedAcousticTrial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 f)
  change ‖shiftedAcousticTrialArrayLift N zg - shiftedAcousticTrialArrayLift N zf‖ ≤ _
  rw [← map_sub (shiftedAcousticTrialArrayLift N)]
  refine (hEmbed N (zg - zf)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hwsub (r : List Letter) :
      W (D N J) r (zg - zf) = W (D N J) r zg - W (D N J) r zf := by
    exact map_sub (W (D N J) r) zg zf
  unfold shiftedProjectedWordNorm
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun r hr => ?_
  have hrlen : r.length ≤ 4 := mem_graphWordsThrough.mp hr
  have hzg :
      (W (D N J) r zg : H) = (shiftedAcousticTrial N).starProjection (du (r ++ w)) :=
    graphTangentialWord_shiftedAcoustic_initialTrace N (hgu r hrlen)
  have hzf :
      (W (D N J) r zf : H) = (shiftedAcousticTrial N).starProjection (dv (r ++ w)) :=
    graphTangentialWord_shiftedAcoustic_initialTrace N (hfv r hrlen)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [hwsub, ← Submodule.norm_coe]
  change ‖(W (D N J) r zg : H) - (W (D N J) r zf : H)‖ ≤ _
  rw [hzg, hzf, ← map_sub ((shiftedAcousticTrial N).starProjection)]
  exact (shiftedAcousticTrial N).norm_starProjection_apply_le _

end NLW
