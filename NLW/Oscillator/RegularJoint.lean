module

public import NLW.Oscillator.SmallSmooth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Joint smoothness of the regular small-frequency transfer

Parameter jets of a homogeneous linear evolution also give joint smoothness in
time and parameter. This applies to the regular Hill generator and to the
explicit phase-twisted and current-normalized column, including at zero frequency.
-/

public section

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Operator ComplexConjugate

namespace NLW

private theorem contDiffOn_succ_of_joint_partials {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set (ℝ × ℝ)} (hS : IsOpen S) {n : ℕ}
    {f fx fy : ℝ → ℝ → X}
    (hx : ∀ p ∈ S, HasDerivAt (fun u => f u p.2) (fx p.1 p.2) p.1)
    (hy : ∀ p ∈ S, HasDerivAt (f p.1) (fy p.1 p.2) p.2)
    (hfx : ContDiffOn ℝ n (Function.uncurry fx) S)
    (hfy : ContDiffOn ℝ n (Function.uncurry fy) S) :
    ContDiffOn ℝ (↑n + 1) (Function.uncurry f) S := by
  let span := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := X)
  let Lx := StrongDual.smulRightL ℝ (ℝ × ℝ) X (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Ly := StrongDual.smulRightL ℝ (ℝ × ℝ) X (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd p (hp : p ∈ S) :
      HasFDerivAt (Function.uncurry f) (Lx (fx p.1 p.2) + Ly (fy p.1 p.2)) p := by
    refine (hasStrictFDerivAt_uncurry_coprod
      (f := f) (f₁ := fun u t => span (fx u t)) (f₂ := fun u t => span (fy u t))
      (Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => (hx q hq).hasFDerivAt)
      (Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => (hy q hq).hasFDerivAt)
      (span.continuous.continuousAt.comp ((hfx.continuousOn p hp).continuousAt (hS.mem_nhds hp)))
      (span.continuous.continuousAt.comp ((hfy.continuousOn p hp).continuousAt (hS.mem_nhds hp)))
      ).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    rfl
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
    ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact ((Lx.contDiff.comp_contDiffOn hfx).add (Ly.contDiff.comp_contDiffOn hfy)).congr
    (fun p hp => (hd p hp).fderiv)

/-- A jointly smooth family of homogeneous linear ODEs with fixed initial data has
jointly smooth solutions on the interior of a bounded parameter and time rectangle. -/
theorem contDiffOn_uncurry_of_hasDerivAt_homogeneous_ode
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b c d : ℝ} (hab : a ≤ b)
    {L : ℝ → ℝ → X →L[ℝ] X} {Y : ℝ → ℝ → X} {x₀ : X}
    (hL : ContDiff ℝ ∞ (Function.uncurry L))
    (h₀ : ∀ k ∈ Icc c d, Y k a = x₀)
    (hY : ∀ k ∈ Icc c d, ∀ t, HasDerivAt (Y k) (L k t (Y k t)) t) :
    ContDiffOn ℝ ∞ (Function.uncurry Y) (Ioo c d ×ˢ Ioo a b) := by
  let S := Ioo c d ×ˢ Ioo a b
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  let A : ℕ → (ℝ × ℝ) → X →L[ℝ] X :=
    Nat.rec (Function.uncurry L) (fun _ Ai p => fderiv ℝ Ai p (1, 0))
  have hA (i : ℕ) : ContDiff ℝ ∞ (A i) := by
    induction i with
    | zero => exact hL
    | succ i ih =>
      exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const
  have hA' (i : ℕ) (k t : ℝ) :
      HasDerivAt (fun u => A i (u, t)) (A (i + 1) (k, t)) k :=
    ((hA i).differentiable (by simp) (k, t)).hasFDerivAt.comp_hasDerivAt k
      ((hasDerivAt_id' k).prodMk (hasDerivAt_const k t))
  apply contDiffOn_infty.mpr
  intro n
  let B (i : ℕ) (k t : ℝ) := A i (k, t)
  obtain ⟨J, hJ₀, hJc, _, hJt, hJk⟩ :=
    exists_linearParameterJet (L := B) (g := fun _ _ _ => 0) hab n
      (fun i _ => (hA i).continuous.continuousOn) (fun _ _ => continuousOn_const)
      (fun i _ k _ t _ => hA' i k t) (fun _ _ k _ _ _ => hasDerivAt_const k 0)
      (fun k hk => HasDerivAt.continuousOn (fun t _ => hY k hk t)) h₀
      (fun k hk t _ => by simpa only [B, A, Nat.rec_zero, Function.uncurry_apply_pair, add_zero] using hY k hk t)
  have hsub : S ⊆ Icc c d ×ˢ Icc a b := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hsmooth (m : ℕ) : ∀ j, j + m ≤ n → ContDiffOn ℝ m (Function.uncurry (J j)) S := by
    induction m with
    | zero =>
      intro j hj
      exact contDiffOn_zero.mpr ((hJc j (by simpa only [add_zero] using hj)).mono hsub)
    | succ m ih =>
      intro j hj
      let F (k t : ℝ) := ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) • B i k t (J (j - i) k t)
      have hsF : ContDiffOn ℝ m (Function.uncurry F) S := by
        apply ContDiffOn.sum
        intro i _
        have hAi : ContDiffOn ℝ m (A i) S := ((hA i).of_le (by simp)).contDiffOn
        exact (hAi.clm_apply (ih (j - i) (by omega))).const_smul _
      apply contDiffOn_succ_of_joint_partials hS (fx := J (j + 1)) (fy := F)
      · intro p hp
        exact (hJk j (by omega) p.1 (hsub hp).1 p.2 (hsub hp).2).hasDerivAt
          (Icc_mem_nhds hp.1.1 hp.1.2)
      · intro p hp
        have ht := (hJt j (by omega) p.1 (hsub hp).1 p.2 (hsub hp).2).hasDerivAt
          (Icc_mem_nhds hp.2.1 hp.2.2)
        rwa [add_linearJetForcing_eq_sum, add_zero] at ht
      · exact ih (j + 1) (by omega)
      · exact hsF
  rw [← hJ₀]
  exact hsmooth n 0 (by simp)

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def matrixEntry (i j : Fin 2) : Mat₂ →L[ℝ] ℝ :=
  (show Mat₂ →ₗ[ℝ] ℝ from
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 fun A => by
    change ‖A i j‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm A i j

private theorem contDiff_matrix_of_entries {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {M : X → Mat₂}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) : ContDiff ℝ ∞ M := by
  have heq : M = fun x =>
      M x 0 0 • (!![1, 0; 0, 0] : Mat₂) + M x 0 1 • (!![0, 1; 0, 0] : Mat₂) +
      M x 1 0 • (!![0, 0; 1, 0] : Mat₂) + M x 1 1 • (!![0, 0; 0, 1] : Mat₂) := by
    funext x
    apply Matrix.ext
    simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, zero_add,
      add_zero, and_self]
  rw [heq]
  exact ((((h 0 0).smul contDiff_const).add ((h 0 1).smul contDiff_const)).add
    ((h 1 0).smul contDiff_const)).add ((h 1 1).smul contDiff_const)

variable {P g : ℝ → ℝ} {α E : ℝ}

/-- The regular small-frequency Hill generator is smooth jointly in frequency and time. -/
theorem contDiff_smallHillGenerator_joint (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => smallHillGenerator P g α E p.1 p.2) := by
  have hℓ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => α * P p.2) :=
    contDiff_const.mul (hP.comp contDiff_snd)
  have hg' := hg.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
  apply contDiff_fst.smul
  apply contDiff_matrix_of_entries
  simp only [Fin.forall_fin_two, smallHillReducedGenerator, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := ((contDiff_fst.mul hℓ).mul hg').div_const E
  exact ⟨⟨hd, contDiff_const.add (((contDiff_fst.pow 2).mul (hℓ.pow 2)).div_const E)⟩,
    ⟨((hg'.pow 2).div_const E).neg, hd.neg⟩⟩

/-- The actual identity-normalized small Hill transfer is smooth on the entire
frequency-time plane, with the matrix operator norm. -/
theorem contDiff_smallHillTransfer_joint (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => smallHillTransfer hP.continuous hg.continuous α E p.1 p.2) := by
  let L (k t : ℝ) := ContinuousLinearMap.mul ℝ Mat₂ (smallHillGenerator P g α E k t)
  have hL : ContDiff ℝ ∞ (Function.uncurry L) :=
    (ContinuousLinearMap.mul ℝ Mat₂).contDiff.comp (contDiff_smallHillGenerator_joint hP hg)
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨k, t⟩
  let a := t - 1
  let b := t + 1
  have hat : a < t := sub_lt_self t zero_lt_one
  have htb : t < b := lt_add_of_pos_right t zero_lt_one
  have hk₁ : k - 1 < k := sub_lt_self k zero_lt_one
  have hk₂ : k < k + 1 := lt_add_of_pos_right k zero_lt_one
  have hex (u : ℝ) := existsUnique_global_affine_ode
    (L := L u) (g := fun _ => 0)
    (hL.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const a (1 : Mat₂)
  choose Y hY using fun u => (hex u).exists
  have hY' (u s : ℝ) := ((hY u).2 s).congr_deriv (add_zero _)
  have hs := contDiffOn_uncurry_of_hasDerivAt_homogeneous_ode
    (c := k - 1) (d := k + 1) (a := a) (b := b) (hat.trans htb).le
    hL (fun u _ => (hY u).1) (fun u _ => hY' u)
  have hloc := hs.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (show (k, t) ∈ Ioo (k - 1) (k + 1) ×ˢ Ioo a b from ⟨⟨hk₁, hk₂⟩, ⟨hat, htb⟩⟩))
  let M := smallHillTransfer hP.continuous hg.continuous α E
  have hMa : ContDiff ℝ ∞ (fun u => M u a) :=
    contDiff_matrix_of_entries (contDiff_smallHillTransfer_entry hP.continuous hg.continuous α E a)
  have hprod := hloc.mul ((hMa.comp contDiff_fst).contDiffAt (x := (k, t)))
  have heq (u : ℝ) : (fun s => Y u s * M u a) = M u := by
    have h₁ : (fun s => Y u s * M u a) a = M u a := by
      change Y u a * M u a = M u a
      rw [(hY u).1, one_mul]
    have h₂ (s : ℝ) := ((hY' u s).mul_const (M u a)).congr_deriv
      (show L u s (Y u s) * M u a = L u s (Y u s * M u a) + 0 by
        simp only [L, ContinuousLinearMap.mul_apply', mul_assoc, add_zero])
    have hM (s : ℝ) :=
      (hasDerivAt_smallHillTransfer hP.continuous hg.continuous α E u s).congr_deriv
        (show smallHillGenerator P g α E u s * M u s = L u s (M u s) + 0 by
          simp only [L, ContinuousLinearMap.mul_apply', add_zero])
    exact (existsUnique_global_affine_ode (L := L u) (g := fun _ => 0)
      (hL.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const a (M u a)).unique
        ⟨h₁, h₂⟩ ⟨rfl, hM⟩
  have hfun : (fun p : ℝ × ℝ => Y p.1 p.2 * M p.1 a) = fun p => M p.1 p.2 :=
    funext fun p => congrFun (heq p.1) p.2
  change ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Y p.1 p.2 * M p.1 a) (k, t) at hprod
  rwa [hfun] at hprod

/-- Every entry of the regular Hill transfer is jointly smooth in frequency and time. -/
theorem contDiff_smallHillTransfer_joint_entry (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      smallHillTransfer hP.continuous hg.continuous α E p.1 p.2 i j) :=
  (matrixEntry i j).contDiff.comp (contDiff_smallHillTransfer_joint hP hg)

/-- Each entry of the transported complex column with its Bloch phase removed and
its current normalized is jointly smooth wherever the input data are smooth and
the radicand is positive. The frequency may be zero. -/
theorem contDiffAt_smallHillTransfer_normalized_entry
    (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    {z : ℝ → Fin 2 → ℂ} {β : ℝ → ℝ} {k : ℝ}
    (hz : ContDiffAt ℝ ∞ z k) (hβ : ContDiffAt ℝ ∞ β k)
    (hpos : 0 < E * (conj (z k 0) * z k 1).im) (t : ℝ) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      (((smallHillTransfer hP.continuous hg.continuous α E p.1 p.2).map Complex.ofRealHom) *ᵥ
        z p.1) i * Complex.exp ((↑(-β p.1 * p.2) : ℂ) * Complex.I) /
        (Real.sqrt (E * (conj (z p.1 0) * z p.1 1).im) : ℂ)) (k, t) := by
  have hz' (j : Fin 2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => z p.1 j) (k, t) :=
    (contDiffAt_pi.mp hz j).comp (k, t) contDiffAt_fst
  have hphase : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => Complex.exp ((↑(-β p.1 * p.2) : ℂ) * Complex.I)) (k, t) :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (k, t)
      ((hβ.comp (k, t) contDiffAt_fst).neg.mul contDiffAt_snd)).mul contDiffAt_const).cexp
  have hcurrent : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => E * (conj (z p.1 0) * z p.1 1).im) (k, t) :=
    contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp (k, t)
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp (k, t)
        (hz' 0)).mul (hz' 1)))
  have hden : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (Real.sqrt (E * (conj (z p.1 0) * z p.1 1).im) : ℂ)) (k, t) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (k, t) (hcurrent.sqrt hpos.ne')
  have hrow (j : Fin 2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      (↑(smallHillTransfer hP.continuous hg.continuous α E p.1 p.2 i j) : ℂ) * z p.1 j)
      (k, t) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (k, t)
      (contDiff_smallHillTransfer_joint_entry (α := α) (E := E) hP hg i j).contDiffAt).mul (hz' j)
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, div_eq_mul_inv] using
    (((hrow 0).add (hrow 1)).mul hphase).mul
      (hden.fun_inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'))

end NLW
