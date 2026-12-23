module

public import NLW.Acoustic.FiniteNonlinearTopOrder
public import NLW.Acoustic.FiniteTrialNormalVelocity
import NLW.Acoustic.FiniteNonlinearTrace
import NLW.Acoustic.FiniteTrialEmbedding
import all NLW.Acoustic.FiniteNonlinearCauchy

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Trial" => shiftedAcousticTrial

/-- Four additional orders of section control bound the continuous norm of
an ordered word at every time in the closed evolution interval, including
both endpoints. -/
theorem FiniteAcousticLocalEvolution.norm_word_le_of_finiteAcousticWordBound
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k m : ℕ}
    {g : C(X, Fin 6 → ℝ)} {G : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V : ℝ → C(X, Fin 6 → ℝ)} {R : ℝ}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {t : ℝ} (ht : t ∈ Icc a b) (w : List Letter)
    (hwk : w.length + 4 ≤ k) (hwm : w.length + 4 ≤ m)
    (hR : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R)
    (hJ : 4 ≤ J) :
    ‖G w t‖ ≤ (536 * √(4 * Real.pi * J ^ 2)) * R := by
  have hd (v : List Letter) (hv : v.length ≤ 4) :
      HasShiftedAcousticTangentialWord J v (shiftedAcousticArrayToL2 (G w t))
        (shiftedAcousticArrayToL2 (G (v ++ w) t)) := by
    induction v with
    | nil => rfl
    | cons j v ih =>
      have hv' : v.length < 4 := Nat.lt_of_succ_le hv
      have hlt : (v ++ w).length < k := by
        rw [List.length_append, Nat.add_comm v.length w.length]
        exact (Nat.add_lt_add_left hv' w.length).trans_le hwk
      refine ⟨shiftedAcousticArrayToL2 (G (v ++ w) t), ih hv'.le, ?_⟩
      have hderiv := shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt 0
        (h.2.2.2.1 t ht (v ++ w) hlt j 0)
      simpa only [HasShiftedAcousticTangentialDeriv, Function.comp_def,
        shiftedAcousticArrayToL2_comp_tangentialFlow, finiteAcousticTangentialFlow_zero,
        ContinuousMap.comp_id, List.cons_append] using hderiv
  have htrace := tendsto_shiftedAcousticArrayLift_trace (J := J) (m := 4)
    (C := 536 * √(4 * Real.pi * J ^ 2))
    (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    (G w t) (fun v => shiftedAcousticArrayToL2 (G (v ++ w) t)) hd
  have hword := h.hasShiftedAcousticTangentialWord ht w
    ((Nat.le_add_right w.length 4).trans hwk)
  have hprojected :=
    (finiteAcousticWordBound_iff_projected J m (shiftedAcousticArrayToL2 (G [] t)) R).mp hR
  apply le_of_tendsto htrace.norm
  refine Eventually.of_forall fun N => ?_
  have hproj :
      (Trial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (G w t)) =
        graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
          ((Trial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (G [] t))) := by
    apply Subtype.ext
    exact (graphTangentialWord_shiftedAcoustic_initialTrace N hword).symm
  rw [hproj]
  refine (norm_shiftedAcousticTrialArrayLift_word_le hJ w _).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((shifted_projected_word_norm_mono J hwm _).trans (hprojected N))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

end NLW
