module

public import NLW.Acoustic.FinitePhysicalReversedAgreement
public import NLW.Acoustic.FiniteNonlinearTopOrder

/-! # Continuity of high words from a top-order bound

Section 4.4, continuation of the outgoing solution ((4.31)): the energy observables are continuous
in time. A local evolution of the finite system carries classical words only through order `m - 5`,
while the outgoing comparison uses the words through order `m - 1`. A uniform bound at order `m`
together with continuity of the state gives, by skewness of the tangential derivatives, continuity
of all words of order less than `m`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NLW

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "H" => L2Array (Fin 6) outerTransverseMeasure

/-- Interpolation for one tangential derivative: if `a` has derivative `e` and
`e` has derivative `f`, then `‖e‖² ≤ ‖a‖ ‖f‖`. -/
theorem HasShiftedAcousticTangentialDeriv.norm_sq_le_mul {J : ℝ} {j : Letter} {a e f : H}
    (h₁ : HasShiftedAcousticTangentialDeriv J j a e)
    (h₂ : HasShiftedAcousticTangentialDeriv J j e f) : ‖e‖ ^ 2 ≤ ‖a‖ * ‖f‖ := by
  rw [← real_inner_self_eq_norm_sq, h₁.inner_eq_neg h₂]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

/-- Section 4.4: under a uniform bound `S` on the words through order `m`, every word of order less
than `m` is continuous wherever the state is. -/
theorem continuousOn_shiftedAcousticWord_of_norm_le {J S : ℝ} {m : ℕ} {I : Set ℝ}
    {u : ℝ → H} (hu : ContinuousOn u I) {d : ℝ → List Letter → H}
    (hd : ∀ t ∈ I, ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w (u t) (d t w))
    (hS : ∀ t ∈ I, ∀ w, w.length ≤ m → ‖d t w‖ ≤ S) :
    ∀ w : List Letter, w.length < m → ContinuousOn (fun t ↦ d t w) I := by
  have hstep (t : ℝ) (ht : t ∈ I) (j : Letter) (w : List Letter) (hw : (j :: w).length ≤ m) :
      HasShiftedAcousticTangentialDeriv J j (d t w) (d t (j :: w)) := by
    obtain ⟨z, hz, hz'⟩ := hd t ht (j :: w) hw
    have he : z = d t w := hz.unique (hd t ht w ((Nat.le_succ _).trans hw))
    rwa [he] at hz'
  intro w
  induction w with
  | nil =>
    intro hm
    refine hu.congr fun t ht ↦ ?_
    exact (hd t ht [] (Nat.zero_le _)).symm
  | cons j w ih =>
    intro hm t ht
    have hm' : w.length + 1 < m := hm
    have h₀ := ih (by omega) t ht
    have h1 : Tendsto (fun s ↦ √(‖d s w - d t w‖ * (2 * S))) (𝓝[I] t) (𝓝 0) := by
      have h := ((h₀.tendsto.sub_const (d t w)).norm.mul_const (2 * S)).sqrt
      simpa using h
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) ?_ h1)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ha := (hstep s hs j w (by simp; omega)).sub' (hstep t ht j w (by simp; omega))
    have hb := (hstep s hs j (j :: w) (by simp; omega)).sub'
      (hstep t ht j (j :: w) (by simp; omega))
    have hf : ‖d s (j :: j :: w) - d t (j :: j :: w)‖ ≤ 2 * S := by
      refine (norm_sub_le _ _).trans ?_
      have h₁ := hS s hs (j :: j :: w) (by simp; omega)
      have h₂ := hS t ht (j :: j :: w) (by simp; omega)
      linarith only [h₁, h₂]
    refine Real.le_sqrt_of_sq_le ((ha.norm_sq_le_mul hb).trans ?_)
    exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)

/-- A word bound at order `m` bounds each individual word through order `m`. -/
theorem FiniteAcousticWordBound.norm_le {J R : ℝ} {m : ℕ} {x : H}
    (h : FiniteAcousticWordBound J m x R) {w : List Letter} (hw : w.length ≤ m) {v : H}
    (hv : HasShiftedAcousticTangentialWord J w x v) : ‖v‖ ≤ R := by
  obtain ⟨d, hd, hR⟩ := h
  rw [hv.unique (hd w hw)]
  refine le_trans ?_ hR
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun w ↦ ‖d w‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (mem_graphWordsThrough.mpr hw)

end NLW
