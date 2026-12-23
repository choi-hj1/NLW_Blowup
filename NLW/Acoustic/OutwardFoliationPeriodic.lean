module

public import NLW.Acoustic.OutwardFoliationHigher
public import NLW.Acoustic.OutwardFoliationScalar
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outward problem with folded time

Lemma 6.5 and Theorem 3(ii), continuation across the light cone, existence for smooth data. The
coefficients and the source are composed with the folding `t ↦ N sin (t / N)` of the time line. The
folded problem is periodic in time and satisfies the same pointwise conditions, so the periodic
solver applies. The folding converges to the identity with all derivatives, locally in time (not
uniformly on the whole line). For each fixed `N`, derivatives through order `m` are bounded on
spatially bounded slabs.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv

/-- The folding of the time line at scale `N`. -/
@[expose] def outwardFoliationFold (N : ℝ) (z : ST) : ST := (N * Real.sin (z.1 / N), z.2)

theorem contDiff_outwardFoliationFold (N : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (outwardFoliationFold N) :=
  (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.div_const N))).prodMk contDiff_snd

private theorem outwardFoliation_word_periodic {f : ST → ℝ} {P : ℝ}
    (hf : Periodic f (P, 0)) (l : List (Fin 4)) : Periodic (D l f) (P, 0) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    intro z
    rw [outwardFoliation_word_cons, spacetimeBasisPartial, spacetimeBasisPartial,
      ← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f z (spacetimeBasisDirection i)) (funext ih)

private theorem outwardFoliation_bounded_of_periodic {f : ST → ℝ} {P R : ℝ} (hP : 0 < P)
    (hf : Continuous f) (hper : Periodic f (P, 0)) :
    ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |f z| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R) :
    IsCompact (Icc 0 P ×ˢ Metric.closedBall (0 : Space) R)).exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨B, fun z hz ↦ ?_⟩
  have h : Periodic (fun t : ℝ ↦ f (t, z.2)) P := fun t ↦ by
    simpa using hper (t, z.2)
  obtain ⟨t, ht, he⟩ := h.exists_mem_Ico₀ hP z.1
  have he' : f z = f (t, z.2) := he
  rw [he']
  exact hB (t, z.2) ⟨⟨ht.1, ht.2.le⟩, by simpa using hz⟩

/-- The two forms of the timelike condition, on the covector `d‖y‖²` and on the
unit conormal, are equivalent up to positive factors. -/
private theorem outwardFoliation_normal_of_covector {a : Fin 4 → Fin 4 → ℝ} {z : ST}
    (hz : 0 < ‖z.2‖)
    (h₁ : ∑ i, ∑ j, a i j * outwardFoliationCovector i z * outwardFoliationCovector j z < 0)
    (h₂ : ∀ p : Fin 4 → ℝ, p ≠ 0 → 0 <
      2 * (∑ i, ∑ j, a i j * outwardFoliationCovector i z * p j) ^ 2 -
        (∑ i, ∑ j, a i j * outwardFoliationCovector i z * outwardFoliationCovector j z) *
          ∑ i, ∑ j, a i j * p i * p j) :
    (∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j < 0) ∧
    ∀ p : Fin 4 → ℝ, p ≠ 0 → 0 <
      2 * (∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * p j) ^ 2 -
        (∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j) *
          ∑ i, ∑ j, a i j * p i * p j := by
  set q : ℝ := 2 * ‖z.2‖ with hq
  have hq0 : 0 < q := by positivity
  have hν (i : Fin 4) : outwardFoliationCovector i z = q * outwardFoliationNormal z.2 i := by
    rw [outwardFoliationCovector, outwardFoliationNormal, real_inner_smul_left, hq]
    field_simp
  have e₁ : ∑ i, ∑ j, a i j * outwardFoliationCovector i z * outwardFoliationCovector j z =
      q ^ 2 * ∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j := by
    simp only [hν, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have e₂ (p : Fin 4 → ℝ) : ∑ i, ∑ j, a i j * outwardFoliationCovector i z * p j =
      q * ∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * p j := by
    simp only [hν, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hq2 : 0 < q ^ 2 := by positivity
  constructor
  · rw [e₁] at h₁
    by_contra h
    exact absurd h₁ (not_lt.mpr (mul_nonneg hq2.le (not_lt.mp h)))
  · intro p hp
    have h := h₂ p hp
    rw [e₁, e₂] at h
    have he : 2 * (q * ∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * p j) ^ 2 -
        q ^ 2 * (∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j) *
          ∑ i, ∑ j, a i j * p i * p j =
        q ^ 2 * (2 * (∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * p j) ^ 2 -
          (∑ i, ∑ j, a i j * outwardFoliationNormal z.2 i * outwardFoliationNormal z.2 j) *
            ∑ i, ∑ j, a i j * p i * p j) := by ring
    rw [he] at h
    exact (mul_pos_iff_of_pos_left hq2).mp h

/-- Lemma 6.5 and Theorem 3(ii), continuation across the light cone, for smooth coefficients and
source: the outward problem with time folded at scale `N` has a solution of every finite order, with
bounded derivatives, vanishing on the ball where the source vanishes. -/
theorem exists_outwardFoliation_folded_solution {a : Fin 4 → Fin 4 → ST → ℝ}
    {b : Fin 4 → ST → ℝ} {c g : ST → ℝ} {r t₀ t' R N : ℝ} (m : ℕ) (hr : 0 ≤ r) (hrt : r < t₀)
    (ht : t₀ < t') (htR : t' < R) (hN : 0 < N) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g)
    (hsymm : ∀ i j z, a i j z = a j i z)
    (hreg : ∀ z : ST, r < ‖z.2‖ → ‖z.2‖ < R →
      (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z < 0) ∧
      ∀ p : Fin 4 → ℝ, p ≠ 0 → 0 <
        2 * (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * p j) ^ 2 -
          (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z) *
            ∑ i, ∑ j, a i j z * p i * p j)
    (hsource : ∀ z : ST, ‖z.2‖ ≤ t₀ → g z = 0) :
    ∃ u : ST → ℝ, ContDiff ℝ (m : ℕ) u ∧ (∀ z : ST, ‖z.2‖ ≤ t₀ → u z = 0) ∧
      (∀ v : List (Fin 4), v.length ≤ m → ∀ R' : ℝ, ∃ B, ∀ z : ST, ‖z.2‖ ≤ R' → |D v u z| ≤ B) ∧
      ∀ z : ST, ‖z.2‖ < t' →
        outwardFoliationOperator (fun i j z ↦ a i j (outwardFoliationFold N z))
          (fun i z ↦ b i (outwardFoliationFold N z)) (fun z ↦ c (outwardFoliationFold N z)) u z =
          g (outwardFoliationFold N z) := by
  have ht₀0 : 0 < t₀ := hr.trans_lt hrt
  obtain ⟨t₁, ht₁, ht₁R⟩ := exists_between htR
  set P : ℝ := 2 * Real.pi * N with hPdef
  have hP : 0 < P := by positivity
  let rate : Angles := (P⁻¹, 0)
  let S (z : Slow) : ST := (N * Real.sin (2 * Real.pi * z.1.1), z.2)
  have hS {n : ℕ∞ω} : ContDiff ℝ n S := by
    refine (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul ?_))).prodMk contDiff_snd
    exact contDiff_fst.comp contDiff_fst
  have hSper (d : Angles) (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) (z : Slow) :
      S (z + (d, 0)) = S z := by
    rcases hd with rfl | rfl
    · refine Prod.ext ?_ (by simp [S])
      change N * Real.sin (2 * Real.pi * (z.1.1 + 1)) = N * Real.sin (2 * Real.pi * z.1.1)
      rw [mul_add, mul_one, Real.sin_add_two_pi]
    · simp [S]
  have hinf (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  let k := m + 7
  have hcomp {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ k (fun z ↦ f (S z)) := (hf.of_le (hinf k)).comp hS
  have hper {f : ST → ℝ} (d) (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) :
      Periodic (fun z ↦ f (S z)) (d, 0) := fun z ↦ congrArg f (hSper d hd z)
  have hcond (z : Slow) (hz₁ : r < ‖z.2‖) (hz₂ : ‖z.2‖ < R) :=
    outwardFoliation_normal_of_covector (a := fun i j ↦ a i j (S z)) (z := S z)
      (hr.trans_lt hz₁) (hreg (S z) hz₁ hz₂).1 (hreg (S z) hz₁ hz₂).2
  obtain ⟨H, hHreg, hH0, hHper, hHeq⟩ := exists_outwardFoliation_scalar (rate := rate)
    (a := fun i j z ↦ a i j (S z)) (b := fun i z ↦ b i (S z)) (c := fun z ↦ c (S z))
    (g := fun z ↦ g (S z)) (k := k) (by omega) hr hrt (ht.trans ht₁) ht₁R
    (fun i j ↦ (hcomp (ha i j)).contDiffOn) (fun i ↦ (hcomp (hb i)).contDiffOn)
    (hcomp hc).contDiffOn (hcomp hg).contDiffOn
    (fun d hd ↦ ⟨fun i j ↦ hper d hd, fun i ↦ hper d hd, hper d hd, hper d hd⟩)
    (fun z i j ↦ hsymm i j (S z)) (fun z hz₁ hz₂ ↦ (hcond z hz₁ hz₂).1)
    (fun z hz₁ hz₂ ↦ (hcond z hz₁ hz₂).2) (fun z hz ↦ hsource (S z) hz)
  -- restriction to the line
  let T : ST →L[ℝ] Slow := ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)
  have hTdir (i : Fin 4) : T (spacetimeBasisDirection i) = outwardFoliationDirection rate i := rfl
  have hT2 (z : ST) : (T z).2 = z.2 := rfl
  have hST (z : ST) : S (T z) = outwardFoliationFold N z := by
    refine Prod.ext ?_ rfl
    change N * Real.sin (2 * Real.pi * (z.1 * P⁻¹)) = N * Real.sin (z.1 / N)
    have : 2 * Real.pi * (z.1 * P⁻¹) = z.1 / N := by
      rw [hPdef]
      field_simp
    rw [this]
  let u₀ : ST → ℝ := fun z ↦ H (T z)
  let O : Set Slow := {z | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hHat (n : ℕ) (hn : n + 5 ≤ k) {z : Slow} (hz : z ∈ O) : ContDiffAt ℝ n H z :=
    (hHreg n hn).contDiffAt (hO.mem_nhds hz)
  -- the cutoff at the outer sphere
  have ht'0 : 0 < t' := ht₀0.trans ht
  let β : ContDiffBump (0 : Space) := ⟨t', (t' + t₁) / 2, ht'0, by linarith⟩
  let u : ST → ℝ := fun z ↦ β z.2 * u₀ z
  have hu₀0 (z : ST) (hz : ‖z.2‖ ≤ t₀) : u₀ z = 0 := hH0 (T z) hz
  have hu0 (z : ST) (hz : ‖z.2‖ ≤ t₀) : u z = 0 := by
    change β z.2 * u₀ z = 0
    rw [hu₀0 z hz, mul_zero]
  have hu : ContDiff ℝ (m : ℕ) u := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    rcases lt_or_ge ‖z.2‖ t₀ with hz | hz
    · have h : u =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with x hx
        exact hu0 x (le_of_lt hx)
      exact contDiffAt_const.congr_of_eventuallyEq h
    rcases lt_or_ge ‖z.2‖ t₁ with hz₁ | hz₁
    · have hβ : ContDiffAt ℝ (m : ℕ) (fun z : ST ↦ β z.2) z :=
        (β.contDiffAt (n := (m : ℕ∞))).comp z contDiffAt_snd
      refine hβ.mul ?_
      exact (hHat m (by omega) (z := T z) ⟨ht₀0.trans_le hz, hz₁⟩).comp z T.contDiff.contDiffAt
    · have h : u =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have hz₂ : (t' + t₁) / 2 < ‖z.2‖ := by linarith
        filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hz₂] with x hx
        have hx' : (t' + t₁) / 2 < ‖x.2‖ := hx
        have : β x.2 = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; exact hx'.le)
        change β x.2 * u₀ x = 0
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h
  have huper : Periodic u (P, 0) := fun z ↦ by
    have h₁ : T (z + (P, 0)) = T z + ((1, 0), 0) := by
      rw [map_add]
      congr 1
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change P * P⁻¹ = 1
        exact mul_inv_cancel₀ hP.ne'
      · change P * 0 = 0
        exact mul_zero _
    change β (z.2 + 0) * H (T (z + (P, 0))) = β z.2 * H (T z)
    rw [h₁, hHper _ (by simp) (T z), add_zero]
  refine ⟨u, hu, hu0, fun v hv R' ↦ ?_, fun z hz ↦ ?_⟩
  · exact outwardFoliation_bounded_of_periodic hP
      (contDiff_outwardFoliation_word (n := 0) v
        (hu.of_le (by exact_mod_cast (show 0 + v.length ≤ m by omega)))).continuous
      (outwardFoliation_word_periodic huper v)
  · have huu : u =ᶠ[𝓝 z] u₀ := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with x hx
      have hx' : ‖x.2‖ < t' := hx
      have : β x.2 = 1 := β.one_of_mem_closedBall (by simpa using hx'.le)
      change β x.2 * u₀ x = u₀ x
      rw [this, one_mul]
    have hop (w : ST → ℝ) (hw : u =ᶠ[𝓝 z] w) :
        outwardFoliationOperator (fun i j z ↦ a i j (outwardFoliationFold N z))
          (fun i z ↦ b i (outwardFoliationFold N z)) (fun z ↦ c (outwardFoliationFold N z)) u z =
        outwardFoliationOperator (fun i j z ↦ a i j (outwardFoliationFold N z))
          (fun i z ↦ b i (outwardFoliationFold N z)) (fun z ↦ c (outwardFoliationFold N z)) w z := by
      have e₂ (i j) : ∂ i (∂ j u) z = ∂ i (∂ j w) z :=
        (outwardFoliation_word_congr [i, j] hw).eq_of_nhds
      have e₁ (i) : ∂ i u z = ∂ i w z := (outwardFoliation_word_congr [i] hw).eq_of_nhds
      simp only [outwardFoliationOperator, e₂, e₁, hw.eq_of_nhds]
    rcases lt_or_ge ‖z.2‖ t₀ with hz₀ | hz₀
    · have h : u =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz₀] with x hx
        exact hu0 x (le_of_lt hx)
      have hg0 : g (outwardFoliationFold N z) = 0 := hsource _ hz₀.le
      have e₁ (i) : ∂ i (fun _ : ST ↦ (0 : ℝ)) = fun _ ↦ 0 := outwardFoliation_word_zero [i]
      rw [hop _ h, hg0]
      simp only [outwardFoliationOperator, e₁, mul_zero, Finset.sum_const_zero, add_zero]
    · have hzO : T z ∈ O := ⟨ht₀0.trans_le hz₀, hz.trans ht₁⟩
      have hH2 : ContDiffAt ℝ (2 : ℕ) H (T z) := hHat 2 (by omega) hzO
      have d₁ (x : ST) (hx : T x ∈ O) (i : Fin 4) :
          ∂ i u₀ x = fderiv ℝ H (T x) (outwardFoliationDirection rate i) := by
        have h : HasFDerivAt u₀ _ x := (((hHat 2 (by omega) hx).differentiableAt
          (by norm_num)).hasFDerivAt).comp x T.hasFDerivAt
        rw [spacetimeBasisPartial, h.fderiv]
        rfl
      have d₂ (i j : Fin 4) : ∂ i (∂ j u₀) z = fderiv ℝ
          (fun x ↦ fderiv ℝ H x (outwardFoliationDirection rate j)) (T z)
            (outwardFoliationDirection rate i) := by
        have h₁ : ∂ j u₀ =ᶠ[𝓝 z]
            fun x ↦ (fun x ↦ fderiv ℝ H x (outwardFoliationDirection rate j)) (T x) := by
          filter_upwards [(hO.preimage T.continuous).mem_nhds hzO] with x hx
          exact d₁ x hx j
        have h₂ : DifferentiableAt ℝ
            (fun x ↦ fderiv ℝ H x (outwardFoliationDirection rate j)) (T z) :=
          ((hH2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
            (differentiableAt_const _)
        have h₃ := h₂.hasFDerivAt.comp z T.hasFDerivAt
        rw [spacetimeBasisPartial, h₁.fderiv_eq]
        exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection i)) h₃.fderiv
      have h := hHeq (T z) hz₀ (hz.trans ht₁)
      rw [hop _ huu]
      simp only [outwardFoliationOperator, d₂, d₁ z hzO, ← hST z]
      exact h

end NLW
