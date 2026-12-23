module

public import NLW.Acoustic.FinitePhysicalSectionVelocity
public import NLW.Acoustic.FinitePhysicalIntervalJoin
public import NLW.Acoustic.FiniteNonlinearLocalSolution

public section

namespace NLW

open Set
open scoped BigOperators Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Array6" => Fin 6 → ℝ

theorem finiteAcousticLocalEvolution_join
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    {a b d c : ℝ} (k : ℕ) (hk : 1 ≤ k)
    {g g' : C(X, Array6)} {G G' : List Letter → ℝ → C(X, Array6)}
    {V V' : ℝ → C(X, Array6)}
    (hab : a < b) (hbd : b < d) (hc : 0 < c)
    (hB : ContinuousOn B (Icc a d))
    (hL : ∀ t ∈ Ico a b,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t c k g G V)
    (hR : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B b d (c / 4) k g' G' V')
    (hcont : ∀ w : List Letter, w.length ≤ k →
      ContinuousOn (fun t => if t < b then G w t else G' w t) (Icc a d))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt (G []) (V t) (Ico a b) t) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a d (c / 4) k g
      (fun w t => if t < b then G w t else G' w t)
      (fun t => if t < b then V t else V' t) := by
  let F : List Letter → ℝ → C(X, Array6) :=
    fun w t => if t < b then G w t else G' w t
  let U : ℝ → C(X, Array6) := fun t => if t < b then V t else V' t
  have hcPos : 0 < c / 4 := div_pos hc (by norm_num)
  have hcLe : c / 4 ≤ c := div_le_self hc.le (by norm_num)
  unfold FiniteAcousticLocalEvolution at hR
  have hF : ∀ w : List Letter, w.length ≤ k → ContinuousOn (F w) (Icc a d) :=
    hcont
  have hData : ∀ t ∈ Icc a d, ∀ x : X,
      (B t x, F [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
          ((B t).prodMk (F [] t))
        (∀ z : Array6, (c / 4) * (∑ i, z i ^ 2) ≤
          z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
        (Matrix.of (C.1 x) *ᵥ U t x) +
          (∑ j, Matrix.of (C.2.1 j x) *ᵥ
            finiteAcousticClockDirections Ω (fun i => F [i] t x) j) =
          (Matrix.of (C.2.2.1 x) *ᵥ F [] t x) + C.2.2.2 x := by
    intro t ht x
    by_cases htb : t < b
    · have hLt := hL t ⟨ht.1, htb⟩
      unfold FiniteAcousticLocalEvolution at hLt
      have htt : t ∈ Icc a t := ⟨ht.1, le_rfl⟩
      obtain ⟨hDom, hCoer, hEq⟩ := (hLt.2.2.2.2 t htt).2 x
      simp only [F, U, ite_eq_left htb]
      refine ⟨hDom, ?_, hEq⟩
      intro z
      have hz : 0 ≤ ∑ i, z i ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (z i))
      exact (mul_le_mul_of_nonneg_right hcLe hz).trans (hCoer z)
    · have htR : t ∈ Icc b d := ⟨le_of_not_gt htb, ht.2⟩
      simpa only [F, U, ite_eq_right htb] using (hR.2.2.2.2 t htR).2 x
  have hU : ContinuousOn U (Icc a d) :=
    continuousOn_finiteAcousticSectionVelocity mode hε α ℓ δ γ Ω hcPos
      (G := F) (V := U) hB (hF [] (Nat.zero_le k)) (fun j => hF [j] hk) hData
  have hJoin : ∀ t ∈ Icc a d, HasDerivWithinAt (F []) (U t) (Icc a d) t :=
    hasDerivWithinAt_join_Icc (f := G []) (g := G' []) (v := V) (w := V')
      hab hbd (hF [] (Nat.zero_le k)) hU hderiv
      (fun t ht => (hR.2.2.2.2 t ht).1)
  have hInit : F [] a = g := by
    have hLa := hL a ⟨le_rfl, hab⟩
    unfold FiniteAcousticLocalEvolution at hLa
    simpa only [F, ite_eq_left hab] using hLa.1
  change FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a d (c / 4) k g F U
  unfold FiniteAcousticLocalEvolution
  refine ⟨hInit, hU, hF, ?_, fun t ht => ⟨hJoin t ht, hData t ht⟩⟩
  intro t ht w hw j s
  by_cases htb : t < b
  · have hLt := hL t ⟨ht.1, htb⟩
    unfold FiniteAcousticLocalEvolution at hLt
    have htt : t ∈ Icc a t := ⟨ht.1, le_rfl⟩
    simpa only [F, ite_eq_left htb] using hLt.2.2.2.1 t htt w hw j s
  · have htR : t ∈ Icc b d := ⟨le_of_not_gt htb, ht.2⟩
    simpa only [F, ite_eq_right htb] using hR.2.2.2.1 t htR w hw j s

end NLW
