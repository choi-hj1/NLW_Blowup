module

public import NLW.Acoustic.FinitePhysicalJet
public import NLW.Acoustic.FinitePhysicalOrdered
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution

public section

open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space

/-- The ordered jet has skew part given by the differential on the
commutator of the physical section generators. -/
theorem finiteAcousticPhysical_jet_skew_of_eq
    (J : ℝ) (Ω : ℝ × ℝ) (t : ℝ) (z : E)
    (h : E → ℝ) (hh : ContDiffAt ℝ 2 h z)
    (b bt : ℝ) (Yb : Fin 4 → ℝ) (u ut : ℝ) (Yu : Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hq : ∀ i : Fin 4,
      q i = fderiv ℝ h z (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2)
    (hM : ∀ i j : Fin 4,
      M i j =
        fderiv ℝ (fun w : E =>
          fderiv ℝ h w (acousticPhysicalSectionGenerators J Ω w.2 j.succ).2) z
          (acousticPhysicalSectionGenerators J Ω z.2 i.succ).2) :
    let Z (k : Fin 5) (x : P) : P :=
      acousticPhysicalSectionGenerators J Ω x.2.2 k
    ∃ df : P →L[ℝ] ℝ,
      (∀ v : P, df v = b * u * v.1 + fderiv ℝ h z v.2) ∧
      (∀ k : Fin 5, df (Z k (t, z)) = finitePhysicalJetV b u q k) ∧
      (∀ k l : Fin 5,
        finitePhysicalJetH b bt Yb u ut Yu M k l -
            finitePhysicalJetH b bt Yb u ut Yu M l k =
          df (fderiv ℝ (Z l) (t, z) (Z k (t, z)) -
              fderiv ℝ (Z k) (t, z) (Z l (t, z)))) := by
  intro Z
  let Y (i : Fin 4) (w : E) : E :=
    (acousticPhysicalSectionGenerators J Ω w.2 i.succ).2
  let df : P →L[ℝ] ℝ :=
    (b * u) • ContinuousLinearMap.fst ℝ ℝ E +
      (fderiv ℝ h z).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hdf (v : P) : df v = b * u * v.1 + fderiv ℝ h z v.2 := by
    simp [df, smul_eq_mul]
  have hfst (i : Fin 4) (x : P) : (Z i.succ x).1 = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hY (i : Fin 4) : Differentiable ℝ (Y i) := by
    have hc := (contDiff_acousticPhysicalSectionGenerators J Ω i.succ).comp
      (contDiff_const (c := (0 : ℝ)) |>.prodMk
        (show ContDiff ℝ ∞ (id : E → E) from contDiff_id))
    exact hc.snd.differentiable (by simp)
  have hdS (i : Fin 4) (v : P) :
      fderiv ℝ (Z i.succ) (t, z) v =
        (0, fderiv ℝ (Y i) z v.2) := by
    have hy := ((hY i).differentiableAt (x := z)).hasFDerivAt
    have hp : HasFDerivAt (fun x : P => x.2)
        (ContinuousLinearMap.snd ℝ ℝ E) (t, z) :=
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
    have hc : HasFDerivAt (fun x : P => Y i x.2)
        ((fderiv ℝ (Y i) z).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, z) := by
      change HasFDerivAt (Y i ∘ (fun x : P => x.2)) _ _
      exact hy.comp (t, z) hp
    have he : Z i.succ = (fun x : P => ((0 : ℝ), Y i x.2)) :=
      funext fun x => Prod.ext (hfst i x) rfl
    have hd : HasFDerivAt (Z i.succ)
        ((0 : P →L[ℝ] ℝ).prod
          ((fderiv ℝ (Y i) z).comp (ContinuousLinearMap.snd ℝ ℝ E))) (t, z) := by
      rw [he]
      exact (hasFDerivAt_const (0 : ℝ) (t, z)).prodMk hc
    rw [hd.fderiv] <;> rfl
  have hd0 : fderiv ℝ (Z 0) (t, z) = 0 :=
    (hasFDerivAt_const ((1 : ℝ), (0 : E)) (t, z)).fderiv
  have hd0apply (v : P) : fderiv ℝ (Z 0) (t, z) v = 0 := by
    rw [hd0] <;> rfl
  have hdtime (k : Fin 5) : fderiv ℝ (Z k) (t, z) (Z 0 (t, z)) = 0 := by
    refine Fin.cases (hd0apply _) (fun i => ?_) k
    rw [hdS]
    change (0, fderiv ℝ (Y i) z 0) = (0 : P)
    rw [map_zero] <;> rfl
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hordered (i j : Fin 4) :
      M i j = fderiv ℝ h z (fderiv ℝ (Y j) z (Y i z)) +
        fderiv ℝ (fderiv ℝ h) z (Y i z) (Y j z) := by
    have hm : M i j =
        fderiv ℝ (fun w => fderiv ℝ h w (Y j w)) z (Y i z) := hM i j
    rw [hm, fderiv_clm_apply hdh (hY j).differentiableAt] <;> rfl
  refine ⟨df, hdf, ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [hdf]
      change b * u * 1 + fderiv ℝ h z 0 = b * u
      simp
    · rw [hdf, hfst i (t, z)]
      change b * u * 0 + fderiv ℝ h z (Y i z) = q i
      rw [mul_zero, zero_add, hq i]
  · intro k l
    refine Fin.cases ?_ (fun i => ?_) k
    · refine Fin.cases ?_ (fun j => ?_) l
      · simp only [sub_self, map_zero]
      · change (b * Yu j + Yb j * u) - (b * Yu j + Yb j * u) = _
        rw [hdtime j.succ, hd0apply]
        simp only [sub_self, map_zero]
    · refine Fin.cases ?_ (fun j => ?_) l
      · change (b * Yu i + Yb i * u) - (b * Yu i + Yb i * u) = _
        rw [hd0apply, hdtime i.succ]
        simp only [sub_self, map_zero]
      · change M i j - M j i = _
        rw [hdS j, hdS i, hdf]
        change M i j - M j i =
          b * u * ((0 : ℝ) - 0) +
            fderiv ℝ h z
              (fderiv ℝ (Y j) z (Y i z) - fderiv ℝ (Y i) z (Y j z))
        simp only [sub_zero, mul_zero, zero_add, map_sub]
        rw [hordered i j, hordered j i]
        have hs := hh.isSymmSndFDerivAt (by norm_num) (Y i z) (Y j z)
        rw [hs] <;> abel

end NLW
