module

public import NLW.Acoustic.OutwardFoliationConstraint

import all NLW.Acoustic.OutwardFoliationCartesian
import all NLW.Acoustic.OutwardFoliationConstraint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forward problem for a second order equation

Section 6.2, (6.6) and (6.3), and Lemma 6.5. A second order equation in the slow variables whose
radial spheres are spacelike is solved outward from a sphere with zero data. The solution comes from
the symmetric first order system, and the constraint `P_i = D_i h` is propagated.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ

section Shell

private theorem exists_outwardFoliation_shell_lower {φ : Slow → ℝ} {s t : ℝ}
    (hφ : ContinuousOn φ {z | s ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ t}) (h₁ : Periodic φ ((1, 0), 0))
    (h₂ : Periodic φ ((0, 1), 0)) (hpos : ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t → 0 < φ z) :
    ∃ A > (0 : ℝ), ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t → A ≤ φ z := by
  obtain ⟨A, hA, h⟩ := (outwardFoliation_isCompact_shell s t).exists_forall_le'
    (hφ.mono fun z hz ↦ hz.2) (a := 0) fun z hz ↦ hpos z hz.2.1 hz.2.2
  refine ⟨A, hA, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨w, hw, hwz, he⟩ := outwardFoliation_reduce z
  rw [he φ h₁ h₂]
  exact h w ⟨hw.1, by rw [mem_ofPred_eq, hwz]; exact ⟨hz₁, hz₂⟩⟩

private theorem exists_outwardFoliation_shell_bound {φ : Slow → ℝ} {s t : ℝ}
    (hφ : ContinuousOn φ {z | s ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ t}) (h₁ : Periodic φ ((1, 0), 0))
    (h₂ : Periodic φ ((0, 1), 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t → |φ z| ≤ B := by
  obtain ⟨B, h⟩ := (outwardFoliation_isCompact_shell s t).exists_bound_of_continuousOn
    (hφ.mono fun z hz ↦ hz.2)
  refine ⟨|B|, abs_nonneg _, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨w, hw, hwz, he⟩ := outwardFoliation_reduce z
  rw [he φ h₁ h₂]
  exact (h w ⟨hw.1, by rw [mem_ofPred_eq, hwz]; exact ⟨hz₁, hz₂⟩⟩).trans (le_abs_self B)

private theorem exists_outwardFoliation_shell_coercive {M : Slow → Mat} {s t : ℝ}
    (hM : ContinuousOn M {z | s ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ t}) (h₁ : Periodic M ((1, 0), 0))
    (h₂ : Periodic M ((0, 1), 0)) (hpos : ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t →
      ∀ ξ : Vec, ξ ≠ 0 → 0 < ξ ⬝ᵥ (Matrix.of (M z) *ᵥ ξ)) :
    ∃ c > (0 : ℝ), ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t →
      ∀ ξ : Vec, c * (∑ i, ξ i ^ 2) ≤ ξ ⬝ᵥ (Matrix.of (M z) *ᵥ ξ) := by
  let T₁ : Set Vec := {ξ | ∑ i, ξ i ^ 2 = 1}
  have hT : IsCompact T₁ := by
    refine (isCompact_Icc (a := fun _ : Fin 6 ↦ (-1 : ℝ)) (b := fun _ ↦ 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun ξ hξ ↦ ?_
    have h (i : Fin 6) : ξ i ^ 2 ≤ 1 := by
      have hξ' : ∑ i, ξ i ^ 2 = 1 := hξ
      rw [← hξ']
      exact Finset.single_le_sum (f := fun i ↦ ξ i ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    exact ⟨fun i ↦ by nlinarith [h i], fun i ↦ by nlinarith [h i]⟩
  have hc : ContinuousOn (fun q : Slow × Vec ↦ q.2 ⬝ᵥ (Matrix.of (M q.1) *ᵥ q.2))
      (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {y : Space | s ≤ ‖y‖ ∧ ‖y‖ ≤ t}) ×ˢ T₁) := by
    have hM' : ContinuousOn (fun q : Slow × Vec ↦ M q.1)
        (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {y : Space | s ≤ ‖y‖ ∧ ‖y‖ ≤ t}) ×ˢ T₁) :=
      hM.comp continuousOn_fst fun q hq ↦ hq.1.2
    have hi (i : Fin 6) : Continuous fun q : Slow × Vec ↦ q.2 i := by fun_prop
    have hij (i j : Fin 6) := ((continuous_apply j).comp (continuous_apply
      (A := fun _ : Fin 6 ↦ Fin 6 → ℝ) i)).comp_continuousOn hM'
    have hrow (i : Fin 6) : ContinuousOn (fun q : Slow × Vec ↦ ∑ j, M q.1 i j * q.2 j)
        (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {y : Space | s ≤ ‖y‖ ∧ ‖y‖ ≤ t}) ×ˢ T₁) :=
      continuousOn_finsetSum _ fun j _ ↦ (hij i j).mul (hi j).continuousOn
    exact continuousOn_finsetSum _ fun i _ ↦ (hi i).continuousOn.mul (hrow i)
  obtain ⟨c, hc0, h⟩ := ((outwardFoliation_isCompact_shell s t).prod hT).exists_forall_le' hc
    (a := 0) fun q hq ↦ hpos q.1 hq.1.2.1 hq.1.2.2 q.2 fun h0 ↦ by
      have h1 : ∑ i, q.2 i ^ 2 = 1 := hq.2
      rw [h0] at h1
      simp at h1
  refine ⟨c, hc0, fun z hz₁ hz₂ ξ ↦ ?_⟩
  obtain ⟨w, hw, hwz, he⟩ := outwardFoliation_reduce z
  rw [he M h₁ h₂]
  have hN0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · have hξ : ξ = 0 := funext fun i ↦ pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i (Finset.mem_univ i))
    simp [hξ]
  · set N : ℝ := ∑ i, ξ i ^ 2 with hN
    have hs : √N ^ 2 = N := Real.sq_sqrt hN0
    have hsp : 0 < √N := Real.sqrt_pos.mpr h0
    have hmem : (√N)⁻¹ • ξ ∈ T₁ := by
      change ∑ i, ((√N)⁻¹ • ξ) i ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [← hN, inv_pow, hs, inv_mul_cancel₀ h0.ne']
    have h' := h (w, (√N)⁻¹ • ξ)
      ⟨⟨hw.1, by rw [mem_ofPred_eq, hwz]; exact ⟨hz₁, hz₂⟩⟩, hmem⟩
    dsimp only at h'
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, hs, inv_mul_eq_div, le_div_iff₀ h0] at h'
    exact h'

end Shell

/-- Section 6.2, (6.3), and Lemma 6.5. Let the principal part `a` be symmetric, negative on the
radial conormal `n`, and let the energy form of `n` be positive. A source vanishing in the ball of
radius `t₀` has a solution vanishing in that ball, on every larger ball inside the annulus of
definition, with a loss of five derivatives. -/
theorem exists_outwardFoliation_scalar {rate : Angles} {a : Fin 4 → Fin 4 → Slow → ℝ}
    {b : Fin 4 → Slow → ℝ} {c g : Slow → ℝ} {r t₀ t₁ R : ℝ} {k : ℕ} (hk : 7 ≤ k)
    (hr : 0 ≤ r) (hrt : r < t₀) (ht : t₀ < t₁) (htR : t₁ < R)
    (ha : ∀ i j, ContDiffOn ℝ k (a i j) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hb : ∀ i, ContDiffOn ℝ k (b i) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hc : ContDiffOn ℝ k c {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hg : ContDiffOn ℝ k g {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hper : ∀ d ∈ ({(1, 0), (0, 1)} : Set Angles), (∀ i j, Periodic (a i j) (d, 0)) ∧
      (∀ i, Periodic (b i) (d, 0)) ∧ Periodic c (d, 0) ∧ Periodic g (d, 0))
    (hsymm : ∀ z i j, a i j z = a j i z)
    (hn : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R →
      ∑ i, ∑ j, a i j z * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j < 0)
    (hpos : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R → ∀ w : Fin 4 → ℝ, w ≠ 0 →
      0 < 2 * (∑ i, ∑ j, a i j z * outwardFoliationNormal z.2 i * w j) ^ 2 -
        (∑ i, ∑ j, a i j z * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j) *
          ∑ i, ∑ j, a i j z * w i * w j)
    (hsource : ∀ z : Slow, ‖z.2‖ ≤ t₀ → g z = 0) :
    ∃ h : Slow → ℝ,
      (∀ m : ℕ, m + 5 ≤ k → ContDiffOn ℝ m h {z | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁}) ∧
      (∀ z : Slow, ‖z.2‖ ≤ t₀ → h z = 0) ∧
      (∀ d ∈ ({(1, 0), (0, 1)} : Set Angles), Periodic h (d, 0)) ∧
      ∀ z : Slow, t₀ ≤ ‖z.2‖ → ‖z.2‖ < t₁ →
        (∑ i, ∑ j, a i j z * fderiv ℝ
          (fun x ↦ fderiv ℝ h x (outwardFoliationDirection rate j)) z
            (outwardFoliationDirection rate i)) +
          (∑ i, b i z * fderiv ℝ h z (outwardFoliationDirection rate i)) + c z * h z = g z := by
  obtain ⟨r₂, hr₂, hr₂t⟩ := exists_between hrt
  obtain ⟨s, hrs, hst⟩ := exists_between hr₂t
  obtain ⟨R₂, hR₂, hR₂R⟩ := exists_between htR
  have hr₂0 : 0 < r₂ := hr.trans_lt hr₂
  have hs0 : 0 < s := hr₂0.trans hrs
  have hnorm : Continuous (fun z : Slow ↦ ‖z.2‖) := continuous_snd.norm
  let e (i : Fin 4) : Slow := outwardFoliationDirection rate i
  let n (i : Fin 4) (z : Slow) : ℝ := outwardFoliationNormal z.2 i
  let Z (μ : Fin 4) (z : Slow) : ℝ := -∑ ν, a μ ν z * n ν z
  let S (l : Fin 4) (z : Slow) : Mat :=
    outwardFoliationFlux (fun i j ↦ a i j z) (fun μ ↦ Z μ z) l
  let Q (z : Slow) : Mat := outwardFoliationLower (fun μ ↦ Z μ z) (fun i ↦ b i z) (c z)
  let f (z : Slow) : Vec := outwardFoliationSource (fun μ ↦ Z μ z) (g z)
  -- regularity and periodicity of the coefficients
  have hnc (i : Fin 4) : ContDiffOn ℝ k (n i) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} := fun z hz ↦ by
    have hz0 : z.2 ≠ 0 := norm_pos_iff.mp (hr.trans_lt hz.1)
    have h : ContDiffAt ℝ k (fun z : Slow ↦ ‖z.2‖⁻¹ • z.2) z :=
      ((contDiffAt_snd.norm ℝ hz0).inv (norm_ne_zero_iff.mpr hz0)).smul contDiffAt_snd
    exact (h.inner ℝ contDiffAt_const).contDiffWithinAt
  have hZc (μ : Fin 4) : ContDiffOn ℝ k (Z μ) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} :=
    (ContDiffOn.sum fun ν _ ↦ (ha μ ν).mul (hnc ν)).neg
  have hSc (l : Fin 4) : ContDiffOn ℝ k (S l) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun μ ↦ ?_) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun ν ↦ ?_) j <;>
        simp only [S, outwardFoliationFlux, Matrix.cons_val_succ, Matrix.cons_val_zero,
          Pi.zero_apply]
    all_goals first
      | exact contDiffOn_const
      | exact hZc l
      | exact ((((hZc μ).mul (ha l ν)).add ((hZc ν).mul (ha μ l))).sub
          ((hZc l).mul (ha μ ν))).neg
  have hQc : ContDiffOn ℝ k Q {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun μ ↦ ?_) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun ν ↦ ?_) j <;>
        simp only [Q, outwardFoliationLower, Matrix.cons_val_succ, Matrix.cons_val_zero,
          Pi.zero_apply]
    all_goals first
      | exact contDiffOn_const
      | exact hZc _
      | exact (hZc _).mul hc
      | exact (hZc _).mul (hb _)
  have hfc : ContDiffOn ℝ k f {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun μ ↦ ?_) i <;>
      simp only [f, outwardFoliationSource, Matrix.cons_val_succ, Matrix.cons_val_zero]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact ((hZc μ).mul hg).neg
  have hnp (i : Fin 4) (d : Angles) : Periodic (n i) (d, 0) := fun z ↦ by simp [n]
  have hZp {d : Angles} (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) (μ : Fin 4) :
      Periodic (Z μ) (d, 0) := fun z ↦ by simp only [Z, (hper d hd).1 _ _ z, hnp _ d z]
  have hSp {d : Angles} (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) (l : Fin 4) :
      Periodic (S l) (d, 0) := fun z ↦ by simp only [S, (hper d hd).1 _ _ z, hZp hd _ z]
  have hd₁ : ((1, 0) : Angles) ∈ ({(1, 0), (0, 1)} : Set Angles) := by simp
  have hd₂ : ((0, 1) : Angles) ∈ ({(1, 0), (0, 1)} : Set Angles) := by simp
  have hsub : {z : Slow | r₂ ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ R₂} ⊆ {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} :=
    fun z hz ↦ ⟨hr₂.trans_le hz.1, hz.2.trans_lt hR₂R⟩
  have hsub' : {z : Slow | r₂ < ‖z.2‖ ∧ ‖z.2‖ < R₂} ⊆ {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} :=
    fun z hz ↦ ⟨hr₂.trans hz.1, hz.2.trans hR₂R⟩
  -- uniform positivity of the mass
  obtain ⟨c₀, hc₀, hcoer⟩ := exists_outwardFoliation_shell_coercive
    (M := fun z ↦ ∑ l, outwardFoliationNormal z.2 l • S l z) (s := r₂) (t := R₂)
    ((ContDiffOn.sum fun l _ ↦ (hnc l).smul (hSc l)).continuousOn.mono hsub)
    (fun z ↦ by simp only [Prod.snd_add, add_zero, hSp hd₁ _ z])
    (fun z ↦ by simp only [Prod.snd_add, add_zero, hSp hd₂ _ z])
    (fun z hz₁ hz₂ ξ hξ ↦ by
      have hz := hsub (show z ∈ {z : Slow | r₂ ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ R₂} from ⟨hz₁, hz₂⟩)
      have h₁ := hn z hz.1 hz.2
      rw [outwardFoliation_mass_eq (fun i j ↦ a i j z) (fun μ ↦ Z μ z)
        (fun i ↦ outwardFoliationNormal z.2 i) (fun _ ↦ rfl) (hsymm z) ξ]
      by_cases hw : (fun l : Fin 4 ↦ ξ l.succ.succ) = 0
      · have hw' (l : Fin 4) : ξ l.succ.succ = 0 := congrFun hw l
        have h01 : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
          by_contra h
          have h₀ : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
          have h₁ : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
          exact hξ (funext fun i ↦ Fin.cases h₀ (Fin.cases h₁ hw') i)
        simp only [hw', mul_zero, Finset.sum_const_zero]
        have := mul_pos (neg_pos.mpr h₁) h01
        linarith
      · have h₂ := hpos z hz.1 hz.2 _ hw
        have h₃ : 0 ≤ (-∑ i, ∑ j, a i j z * outwardFoliationNormal z.2 i *
            outwardFoliationNormal z.2 j) * (ξ 0 ^ 2 + ξ 1 ^ 2) :=
          mul_nonneg (by linarith) (by positivity)
        linarith)
  have hsrc (z : Slow) (hz : ‖z.2‖ ≤ t₀) : f z = 0 := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ fun μ ↦ ?_) i <;>
      simp [f, outwardFoliationSource, hsource z hz]
  obtain ⟨u, hureg, hu0, huper, hueq⟩ := exists_outwardFoliation_cartesian (rate := rate)
    (S := S) (Q := Q) (f := f) (by omega : 6 ≤ k) hc₀ hr₂0.le hr₂t ht hR₂
    (fun l ↦ (hSc l).mono hsub') (hQc.mono hsub') (hfc.mono hsub')
    (fun d hd ↦ ⟨hSp hd, fun z ↦ by
      simp only [Q, hZp hd _ z, (hper d hd).2.1 _ z, (hper d hd).2.2.1 z], fun z ↦ by
      simp only [f, hZp hd _ z, (hper d hd).2.2.2 z]⟩)
    (fun z _ _ l ↦ outwardFoliationFlux_isSymm _ _ (hsymm z) l)
    (fun z hz₁ hz₂ ξ ↦ hcoer z hz₁.le hz₂.le ξ) hsrc
  -- the system holds in the whole punctured ball
  let Ω : Set Slow := {z | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const)
  have hu2 {z : Slow} (hz : z ∈ Ω) : ContDiffAt ℝ 2 u z :=
    (hureg 2 (by omega)).contDiffAt (hΩ.mem_nhds hz)
  have hunear {z : Slow} (hz : ‖z.2‖ < t₀) : u =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt hnorm continuous_const).mem_nhds hz] with x hx
    exact hu0 x (le_of_lt hx)
  have hsys {z : Slow} (hz : z ∈ Ω) : ∑ i, Matrix.of (S i z) *ᵥ fderiv ℝ u z (e i) =
      Matrix.of (Q z) *ᵥ u z + f z := by
    rcases lt_or_ge ‖z.2‖ t₀ with h | h
    · rw [(hunear h).fderiv_eq, hu0 z h.le, hsrc z h.le]
      simp
    · exact hueq z h hz.2
  let H (z : Slow) : ℝ := u z 0
  let P (ν : Fin 4) (z : Slow) : ℝ := u z ν.succ.succ
  have hcomp {z : Slow} (hz : z ∈ Ω) (i : Fin 6) (v : Slow) :
      fderiv ℝ (fun x ↦ u x i) z v = fderiv ℝ u z v i := by
    have h := hasFDerivAt_pi'.mp ((hu2 hz).differentiableAt (by simp)).hasFDerivAt i
    rw [h.fderiv]
    rfl
  have hcomp2 {z : Slow} (hz : z ∈ Ω) (i : Fin 6) : ContDiffAt ℝ 2 (fun x ↦ u x i) z :=
    contDiffAt_pi.mp (hu2 hz) i
  have hrow0 {z : Slow} (hz : z ∈ Ω) :
      ∑ l, Z l z * fderiv ℝ H z (e l) = ∑ l, Z l z * P l z := by
    have h := congrFun (hsys hz) 0
    rw [Finset.sum_apply, Pi.add_apply, outwardFoliationLower_mulVec_zero] at h
    simp only [S, outwardFoliationFlux_mulVec_zero, ← hcomp hz] at h
    exact h.trans (add_zero _)
  have hcon {z : Slow} (hz : z ∈ Ω) (hz' : r₂ < ‖z.2‖) :
      (∑ i, ∑ j, a i j z * fderiv ℝ (P j) z (e i)) + (∑ i, b i z * P i z) + c z * H z = g z ∧
        ∀ ν, ∑ l, Z l z * (fderiv ℝ (P l) z (e ν) - fderiv ℝ (P ν) z (e l)) = 0 := by
    have hzA : r < ‖z.2‖ ∧ ‖z.2‖ < R := ⟨hr₂.trans hz', hz.2.trans htR⟩
    refine outwardFoliation_algebraic_constraints (fun i j ↦ a i j z) (fun μ ↦ Z μ z)
      (fun i ↦ b i z) (c z) (g z) (n := fun i ↦ n i z) (P := fun i ↦ P i z)
      (D := fun l ν ↦ fderiv ℝ (P ν) z (e l)) (h := H z) (fun _ ↦ rfl) (hn z hzA.1 hzA.2)
      (hpos z hzA.1 hzA.2) fun μ ↦ ?_
    have h := congrFun (hsys hz) μ.succ.succ
    rw [Finset.sum_apply, Pi.add_apply, outwardFoliationLower_mulVec_succ] at h
    simp only [S, outwardFoliationFlux_mulVec_succ, ← hcomp hz] at h
    exact h
  -- the constraint
  let C (ν : Fin 4) (z : Slow) : ℝ := P ν z - fderiv ℝ H z (e ν)
  have hHd {z : Slow} (hz : z ∈ Ω) : DifferentiableAt ℝ (fderiv ℝ H) z :=
    ((hcomp2 hz 0).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hPd {z : Slow} (hz : z ∈ Ω) (ν : Fin 4) : DifferentiableAt ℝ (P ν) z :=
    (hcomp2 hz _).differentiableAt (by simp)
  have hsecond {z : Slow} (hz : z ∈ Ω) (ν : Fin 4) :
      HasFDerivAt (fun x ↦ fderiv ℝ H x (e ν))
        ((ContinuousLinearMap.apply ℝ ℝ (e ν)).comp (fderiv ℝ (fderiv ℝ H) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (e ν)).hasFDerivAt.comp z (hHd hz).hasFDerivAt
  have hCd {z : Slow} (hz : z ∈ Ω) (ν : Fin 4) : DifferentiableAt ℝ (C ν) z :=
    (hPd hz ν).sub (hsecond hz ν).differentiableAt
  have hCfd {z : Slow} (hz : z ∈ Ω) (ν : Fin 4) (v : Slow) :
      fderiv ℝ (C ν) z v = fderiv ℝ (P ν) z v - fderiv ℝ (fderiv ℝ H) z v (e ν) := by
    have h := ((hPd hz ν).hasFDerivAt.sub (hsecond hz ν)).fderiv
    have h' : fderiv ℝ (C ν) z = _ := h
    rw [h']
    rfl
  have hsymm2 {z : Slow} (hz : z ∈ Ω) (v w : Slow) :
      fderiv ℝ (fderiv ℝ H) z v w = fderiv ℝ (fderiv ℝ H) z w v :=
    (hcomp2 hz 0).isSymmSndFDerivAt (by simp) v w
  have hCzero (ν : Fin 4) (z : Slow) (hz : ‖z.2‖ ≤ s) : C ν z = 0 := by
    have hz' := hz.trans_lt hst
    have h : H =ᶠ[𝓝 z] fun _ ↦ 0 := (hunear hz').mono fun x hx ↦ by
      change u x 0 = 0
      rw [hx]
      rfl
    have h' : P ν z = 0 := by
      change u z _ = 0
      rw [hu0 z hz'.le]
      rfl
    change P ν z - _ = 0
    rw [h.fderiv_eq, h']
    simp
  have hCper {d : Angles} (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) (ν : Fin 4) :
      Periodic (C ν) (d, 0) := fun z ↦ by
    have hHp : Periodic H (d, 0) := fun x ↦ congrFun (huper d hd x) 0
    have h : fderiv ℝ H (z + (d, 0)) = fderiv ℝ H z := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun f ↦ fderiv ℝ f z) (funext hHp)
    have hP : P ν (z + (d, 0)) = P ν z := congrFun (huper d hd z) _
    simp only [C, h, hP]
  have hAnn : IsOpen {z : Slow | r < ‖z.2‖ ∧ ‖z.2‖ < R} :=
    (isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const)
  have hZper {d : Angles} (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) (ν l : Fin 4) :
      Periodic (fun z ↦ fderiv ℝ (Z l) z (e ν)) (d, 0) := fun z ↦ by
    dsimp only
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f z (e ν)) (funext (hZp hd l))
  have hZ1 (l : Fin 4) : ContDiffOn ℝ 1 (Z l) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} :=
    (hZc l).of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hB (ν l : Fin 4) := exists_outwardFoliation_shell_bound (s := s) (t := R₂)
    (φ := fun z ↦ fderiv ℝ (Z l) z (e ν))
    ((((hZ1 l).continuousOn_fderiv_of_isOpen hAnn le_rfl).clm_apply continuousOn_const).mono
      fun z hz ↦ hsub ⟨hrs.le.trans hz.1, hz.2⟩) (hZper hd₁ ν l) (hZper hd₂ ν l)
  choose B₁ hB₁0 hB₁ using hB
  obtain ⟨A₀, hA₀, hA⟩ := exists_outwardFoliation_shell_lower (s := s) (t := R₂)
    (φ := fun z ↦ ∑ l, Z l z * n l z)
    ((ContDiffOn.sum fun l _ ↦ (hZc l).mul (hnc l)).continuousOn.mono
      fun z hz ↦ hsub ⟨hrs.le.trans hz.1, hz.2⟩)
    (fun z ↦ by simp only [hZp hd₁ _ z, hnp _ _ z]) (fun z ↦ by simp only [hZp hd₂ _ z, hnp _ _ z])
    (fun z hz₁ hz₂ ↦ by
      have hz := hsub (show z ∈ {z : Slow | r₂ ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ R₂} from ⟨hrs.le.trans hz₁, hz₂⟩)
      have h := hn z hz.1 hz.2
      have he : ∑ l, Z l z * n l z = -∑ i, ∑ j, a i j z * outwardFoliationNormal z.2 i *
          outwardFoliationNormal z.2 j := by
        simp only [Z, n, Fin.sum_univ_four]
        ring
      rw [he]
      linarith)
  have hCall {z : Slow} (hz : z ∈ Ω) (ν : Fin 4) : C ν z = 0 := by
    have hin (x : Slow) (hx₁ : s ≤ ‖x.2‖) (hx₂ : ‖x.2‖ ≤ ‖z.2‖) : x ∈ Ω :=
      ⟨hs0.trans_le hx₁, hx₂.trans_lt hz.2⟩
    have hle (x : Slow) (hx₂ : ‖x.2‖ ≤ ‖z.2‖) : ‖x.2‖ ≤ R₂ := hx₂.trans (hz.2.trans hR₂).le
    refine outwardFoliation_transport_zero (rate := rate) (C := C) (Z := Z)
      (B := fun ν l x ↦ fderiv ℝ (Z l) x (e ν)) (t := ‖z.2‖) (B₀ := ∑ ν, ∑ l, B₁ ν l) hs0 hA₀
      (Finset.sum_nonneg fun ν _ ↦ Finset.sum_nonneg fun l _ ↦ hB₁0 ν l)
      (fun ν x hx₁ hx₂ ↦ hCd (hin x hx₁ hx₂) ν) (hCper hd₁) (hCper hd₂) hCzero
      (fun x hx₁ hx₂ ↦ hA x hx₁ (hle x hx₂))
      (fun ν l x hx₁ hx₂ ↦ ((hB₁ ν l x hx₁ (hle x hx₂)).trans
        (Finset.single_le_sum (f := fun l ↦ B₁ ν l) (fun i _ ↦ hB₁0 ν i)
          (Finset.mem_univ l))).trans (Finset.single_le_sum (f := fun ν ↦ ∑ l, B₁ ν l)
            (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ hB₁0 i l) (Finset.mem_univ ν)))
      (fun ν x hx₁ hx₂ ↦ ?_) ν z le_rfl
    have hxΩ := hin x hx₁ hx₂
    have hZd (l : Fin 4) : DifferentiableAt ℝ (Z l) x :=
      ((hZ1 l).contDiffAt (hAnn.mem_nhds ⟨hr₂.trans (hrs.trans_le hx₁),
        hxΩ.2.trans htR⟩)).differentiableAt (by simp)
    have hzero : (fun w ↦ ∑ l, Z l w * C l w) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hΩ.mem_nhds hxΩ] with w hw
      have h := hrow0 hw
      simp only [C, mul_sub, Finset.sum_sub_distrib]
      rw [h, sub_self]
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      (hZd l).hasFDerivAt.mul (hCd hxΩ l).hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ ∑ l, Z l w * C l w) x = _ at hsum
    rw [hzero.fderiv_eq] at hsum
    have h₁ := congrArg (fun L : Slow →L[ℝ] ℝ ↦ L (e ν)) hsum
    simp only [hasFDerivAt_const (0 : ℝ) x |>.fderiv, zero_apply, sum_apply, add_apply, smul_apply,
      smul_eq_mul] at h₁
    have h₂ := (hcon hxΩ (hrs.trans_le hx₁)).2 ν
    have h₃ (l : Fin 4) : fderiv ℝ (C l) x (e ν) - fderiv ℝ (C ν) x (e l) =
        fderiv ℝ (P l) x (e ν) - fderiv ℝ (P ν) x (e l) := by
      rw [hCfd hxΩ, hCfd hxΩ, hsymm2 hxΩ (e ν) (e l)]
      ring
    simp only [← h₃] at h₂
    change ∑ l, Z l x * fderiv ℝ (C ν) x (e l) = _
    simp only [Fin.sum_univ_four] at h₁ h₂ ⊢
    linear_combination -h₁ - h₂
  refine ⟨H, fun m hm ↦ contDiffOn_pi.mp (hureg m hm) 0, fun z hz ↦ ?_,
    fun d hd z ↦ congrFun (huper d hd z) 0, fun z hz₀ hz₁ ↦ ?_⟩
  · change u z 0 = 0
    rw [hu0 z hz]
    rfl
  · have hz : z ∈ Ω := ⟨(hs0.trans hst).trans_le hz₀, hz₁⟩
    have h := (hcon hz (hr₂t.trans_le hz₀)).1
    have hPz (i : Fin 4) : P i z = fderiv ℝ H z (e i) := sub_eq_zero.mp (hCall hz i)
    have hPn (j : Fin 4) : P j =ᶠ[𝓝 z] fun x ↦ fderiv ℝ H x (e j) := by
      filter_upwards [hΩ.mem_nhds hz] with x hx
      exact sub_eq_zero.mp (hCall hx j)
    have hPf (j : Fin 4) : fderiv ℝ (P j) z = fderiv ℝ (fun x ↦ fderiv ℝ H x (e j)) z :=
      (hPn j).fderiv_eq
    simp only [hPz, hPf] at h
    exact h

end NLW
